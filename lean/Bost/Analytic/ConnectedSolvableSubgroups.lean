module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open scoped commutatorElement Pointwise
open Set

namespace Bost.Analytic

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem commutator_closures_le (U V : Subgroup H) :
    ⁅U.topologicalClosure, V.topologicalClosure⁆ ≤ (⁅U, V⁆).topologicalClosure := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  let C := (⁅U, V⁆ : Subgroup H).topologicalClosure
  have hC : IsClosed (C : Set H) := Subgroup.isClosed_topologicalClosure _
  change ⁅x, y⁆ ∈ C
  have hcontL : Continuous (fun a : H => ⁅a, y⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  apply closure_minimal (t := (fun a : H => ⁅a, y⁆) ⁻¹' (C : Set H)) _ (hC.preimage hcontL) hx
  intro a ha
  have hcontR : Continuous (fun b : H => ⁅a, b⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  apply closure_minimal (t := (fun b : H => ⁅a, b⁆) ⁻¹' (C : Set H)) _ (hC.preimage hcontR) hy
  intro b hb
  exact (Subgroup.le_topologicalClosure (⁅U, V⁆)) (Subgroup.commutator_mem_commutator ha hb)

theorem derivedSeries_le_closure_map_of_denseRange (f : G →* H) (hf : DenseRange f) (n : ℕ) :
    derivedSeries H n ≤ ((derivedSeries G n).map f).topologicalClosure := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero, ← MonoidHom.range_eq_map]
    intro x _
    exact hf x
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact (Subgroup.commutator_mono ih ih).trans (commutator_closures_le _ _)

theorem isSolvable_of_denseRange [T1Space H] [Group.IsSolvable G] (f : G →* H) (hf : DenseRange f) :
    Group.IsSolvable H := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp inferInstance
  refine ⟨⟨n, le_antisymm ((derivedSeries_le_closure_map_of_denseRange f hf n).trans ?_) bot_le⟩⟩
  rw [hn, Subgroup.map_bot]
  exact Subgroup.topologicalClosure_minimal _ le_rfl (by simpa only [Subgroup.coe_bot] using isClosed_singleton)

theorem isSolvable_topologicalClosure [T1Space H] (U : Subgroup H) [Group.IsSolvable U] :
    Group.IsSolvable U.topologicalClosure := by
  let hTopo : IsTopologicalGroup ↥U.topologicalClosure :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup U.topologicalClosure.subtype
  exact @isSolvable_of_denseRange U U.topologicalClosure inferInstance inferInstance inferInstance hTopo
    inferInstance inferInstance (Subgroup.inclusion U.le_topologicalClosure)
    ((denseRange_inclusion_iff subset_closure).mpr subset_rfl)

theorem isSolvable_sup_normal (U V : Subgroup G) [U.Normal] [Group.IsSolvable U] [Group.IsSolvable V] :
    Group.IsSolvable ↥(U ⊔ V) := by
  let P := U ⊔ V
  let M := U.subgroupOf P
  have : M.Normal := Subgroup.Normal.subgroupOf (G := G) inferInstance P
  let f : V →* P ⧸ M := (QuotientGroup.mk' M).comp (Subgroup.inclusion le_sup_right)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hp : (p : G) ∈ (U : Set G) * (V : Set G) := by
      rw [← Subgroup.normal_mul]
      exact p.property
    obtain ⟨a, ha, b, hb, hab⟩ := hp
    let a' : P := ⟨a, (show U ≤ P from le_sup_left) ha⟩
    let b' : P := ⟨b, (show V ≤ P from le_sup_right) hb⟩
    have hprod : a' * b' = p := Subtype.ext hab
    have hqa : QuotientGroup.mk' M a' = 1 := (QuotientGroup.eq_one_iff (N := M) a').mpr ha
    refine ⟨⟨b, hb⟩, ?_⟩
    change QuotientGroup.mk' M b' = QuotientGroup.mk' M p
    rw [← hprod, map_mul, hqa, one_mul]
  let : Group.IsSolvable (P ⧸ M) := Group.isSolvable_of_surjective hf
  let fM : M →* U := (P.subtype.comp M.subtype).codRestrict U (fun x => x.property)
  let : Group.IsSolvable M := Group.isSolvable_of_isSolvable_injective (f := fM) fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun u : U => (u : G)) h))
  exact Group.isSolvable_of_subgroup_quotient M

theorem closedConnectedSolvableNormalSup [T1Space H] (U V : Subgroup H) [U.Normal] [V.Normal]
    [Group.IsSolvable U] [Group.IsSolvable V] (hU : IsConnected (U : Set H)) (hV : IsConnected (V : Set H)) :
    let P := (U ⊔ V).topologicalClosure
    IsClosed (P : Set H) ∧ IsConnected (P : Set H) ∧ P.Normal ∧ Group.IsSolvable P := by
  have : Group.IsSolvable ↥(U ⊔ V) := isSolvable_sup_normal U V
  refine ⟨Subgroup.isClosed_topologicalClosure _, ?_, Subgroup.is_normal_topologicalClosure _, isSolvable_topologicalClosure _⟩
  rw [Subgroup.topologicalClosure_coe, Subgroup.normal_mul]
  have hmul : Continuous (fun p : H × H => p.1 * p.2) := continuous_fst.mul continuous_snd
  rw [← Set.image_mul_prod]
  exact ((hU.prod hV).image (fun p : H × H => p.1 * p.2) hmul.continuousOn).closure

end Bost.Analytic

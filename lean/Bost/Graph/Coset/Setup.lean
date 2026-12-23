module

public import Bost.Graph.Reduction
public import Bost.Analytic.CosetStabilizers

@[expose] public section

noncomputable section
open Set Topology
open scoped Pointwise

namespace Bost.Graph

open Analytic Analytic.CosetGraph

universe u

theorem compactSpace_of_eq_lift {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) (V : OpenSubgroup (ComponentQuotient G))
    (hV : IsCompact (V : Set (ComponentQuotient G))) (he : H = liftOpenSubgroup G V) :
    CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) := by
  subst he
  exact compactSpace_componentQuotient_lift G V hV

theorem compactSpace_of_identityComponent_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) (hH : identityComponent G ≤ H.toSubgroup)
    (C : Set (ComponentQuotient G)) (hC : IsCompact C)
    (hHC : ∀ h ∈ H, componentProjection G h ∈ C) :
    CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) := by
  let V : OpenSubgroup (ComponentQuotient G) :=
    ⟨H.toSubgroup.map (componentProjection G), QuotientGroup.isOpenMap_coe _ H.isOpen⟩
  refine compactSpace_of_eq_lift H V
    (hC.of_isClosed_subset V.isClosed (by rintro _ ⟨h, hh, rfl⟩; exact hHC h hh)) ?_
  ext g
  constructor
  · intro hg
    exact ⟨g, hg, rfl⟩
  · rintro ⟨h, hh, hhg⟩
    have hc : h⁻¹ * g ∈ identityComponent G := QuotientGroup.eq.mp hhg
    simpa using H.mul_mem hh (hH hc)

theorem compact_label_stabilizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup (ComponentQuotient G))
    (hU : IsCompact (U : Set (ComponentQuotient G))) [MulAction G (Vertex U)]
    (hsmul : ∀ (g : G) (x : Vertex U), g • x = componentProjection G g • x)
    (hX : ∀ x : Vertex U, IsOpen (MulAction.stabilizer G x : Set G))
    (S : Finset (EFin (Vertex U))) (hS : S.Nonempty) :
    CompactSpace (labelStabilizer hX S ⧸ Subgroup.connectedComponentOfOne (labelStabilizer hX S)) := by
  obtain ⟨m, hm⟩ := hS
  let F : Finset (Vertex U) := m.property.2.1.toFinset
  have hF : F.Nonempty := by
    refine m.property.2.1.toFinset_nonempty.mpr (Function.support_nonempty_iff.mpr fun h0 => ?_)
    have h1 := m.property.2.2
    rw [h0] at h1
    simp at h1
  refine compactSpace_of_identityComponent_le _ ?_ _ (setwiseStabilizer_isCompact U hU F hF) ?_
  · intro c hc
    have hc1 : componentProjection G c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
    refine Finset.inf_induction (p := fun H : OpenSubgroup G => c ∈ H) (OpenSubgroup.mem_top c)
      (fun H₁ h₁ H₂ h₂ => OpenSubgroup.mem_inf.mpr ⟨h₁, h₂⟩) (fun m' _ => ?_)
    change translate c m' = m'
    refine Subtype.ext (funext fun x => ?_)
    rw [translate_apply, hsmul, map_inv, hc1, inv_one, one_smul]
  · intro h hh
    have ht : translate h m = m := (Finset.inf_le (f := measureStabilizer hX) hm) hh
    change componentProjection G h • (F : Set (Vertex U)) = F
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [F, Set.Finite.coe_toFinset, Function.mem_support]
    have hy := congrFun (congrArg Subtype.val ht) y
    rw [translate_apply, hsmul, map_inv] at hy
    rw [hy]

theorem cosetSetup : CosetSetup.{u} := by
  intro G _ _ _ _ _ _ hgen
  obtain ⟨K, hK, hKgen⟩ := hgen
  obtain ⟨U, hU⟩ := exists_compactOpenSubgroup (ComponentQuotient G)
  let π := componentProjection G
  let act : MulAction G (Vertex U) := MulAction.compHom _ π
  have hsmul : ∀ (g : G) (x : Vertex U), g • x = π g • x := fun _ _ => rfl
  have hX : ∀ x : Vertex U, IsOpen (MulAction.stabilizer G x : Set G) := fun x =>
    (stabilizer_isOpen (ComponentQuotient G) x).preimage (continuous_componentProjection G)
  have htr : MulAction.IsPretransitive G (Vertex U) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, hg⟩ := surjective_componentProjection G (b * a⁻¹)
    refine ⟨g, ?_⟩
    rw [hsmul]
    change (QuotientGroup.mk (π g * a) : Vertex U) = QuotientGroup.mk b
    rw [show π g = b * a⁻¹ from hg, inv_mul_cancel_right]
  refine ⟨Vertex U, act, htr, graph U K, hX, connected U K hKgen, finite_neighborSet U K hU hK,
    fun g x y => ⟨fun h => ?_, fun h => ?_⟩, fun S hS => ?_⟩
  · rw [hsmul, hsmul] at h
    simpa only [inv_smul_smul] using adj_smul U K (π g)⁻¹ h
  · rw [hsmul, hsmul]
    exact adj_smul U K (π g) h
  exact compact_label_stabilizer U hU hsmul hX S hS

end Bost.Graph

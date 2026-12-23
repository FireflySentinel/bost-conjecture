module

public import Bost.Analytic.ComponentQuotient
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

open Set Topology
open scoped Pointwise

namespace Bost.Analytic.CosetGraph

variable {Q : Type*} [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]

abbrev Vertex (U : OpenSubgroup Q) := Q ⧸ U.toSubgroup

abbrev base (U : OpenSubgroup Q) : Vertex U := QuotientGroup.mk 1

instance vertexDiscrete (U : OpenSubgroup Q) : DiscreteTopology (Vertex U) :=
  QuotientGroup.discreteTopology U.isOpen

theorem vertex_countable (U : OpenSubgroup Q) [SecondCountableTopology Q] : Countable (Vertex U) :=
  countable_of_Lindelof_of_discrete

variable (U : OpenSubgroup Q) (C : Set Q)

def graph : SimpleGraph (Vertex U) where
  Adj x y := x ≠ y ∧ ∃ a c : Q, c ∈ C ∪ C⁻¹ ∧
    x = QuotientGroup.mk a ∧ y = QuotientGroup.mk (a * c)
  symm := ⟨fun x y => by
    rintro ⟨hne, a, c, hc, rfl, rfl⟩
    refine ⟨hne.symm, a * c, c⁻¹, ?_, rfl, ?_⟩
    · rcases hc with hc | hc
      · exact Or.inr (by simpa using hc)
      · exact Or.inl hc
    · rw [mul_assoc, mul_inv_cancel, mul_one]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [IsTopologicalGroup Q] in
theorem adj_smul (g : Q) {x y : Vertex U} (hxy : (graph U C).Adj x y) :
    (graph U C).Adj (g • x) (g • y) := by
  obtain ⟨hne, a, c, hc, rfl, rfl⟩ := hxy
  refine ⟨(MulAction.injective g).ne hne, g * a, c, hc, rfl, ?_⟩
  change QuotientGroup.mk (s := U.toSubgroup) (g * (a * c)) = QuotientGroup.mk (g * a * c)
  rw [mul_assoc]

def actionHom (g : Q) : graph U C →g graph U C where
  toFun := fun x => g • x
  map_rel' := adj_smul U C g

omit [IsTopologicalGroup Q] in
theorem connected (hgen : Subgroup.closure C = ⊤) : (graph U C).Connected := by
  have home (g : Q) : (graph U C).Reachable (base U) (QuotientGroup.mk g) := by
    have hg : g ∈ Subgroup.closure C := by simp [hgen]
    induction hg using Subgroup.closure_induction with
    | mem c hc =>
      by_cases he : base U = (QuotientGroup.mk c : Vertex U)
      · exact he ▸ SimpleGraph.Reachable.refl _
      · exact ⟨(show (graph U C).Adj (base U) (QuotientGroup.mk c) from
          ⟨he, 1, c, Or.inl hc, rfl, by rw [one_mul]⟩).toWalk⟩
    | one => exact .refl _
    | mul a b _ _ ha hb =>
      have h := hb.map (actionHom U C a)
      change (graph U C).Reachable (QuotientGroup.mk (a * 1)) (QuotientGroup.mk (a * b)) at h
      rw [mul_one] at h
      exact ha.trans h
    | inv a _ ha =>
      have h := ha.symm.map (actionHom U C a⁻¹)
      change (graph U C).Reachable (QuotientGroup.mk (a⁻¹ * a)) (QuotientGroup.mk (a⁻¹ * 1)) at h
      rw [inv_mul_cancel, mul_one] at h
      exact h
  refine { preconnected := ?_, nonempty := ⟨base U⟩ }
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact (home a).symm.trans (home b)

theorem finite_neighborSet (hU : IsCompact (U : Set Q)) (hC : IsCompact C) (x : Vertex U) :
    ((graph U C).neighborSet x).Finite := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  let K : Set Q := (U : Set Q) * (C ∪ C⁻¹)
  have hK : IsCompact K := hU.mul (hC.union hC.inv)
  have hF := (hK.image (QuotientGroup.continuous_mk.comp (continuous_const_mul a) :
    Continuous (fun b : Q => (QuotientGroup.mk (a * b) : Vertex U)))).finite_of_discrete
  refine hF.subset ?_
  rintro y ⟨_, b, c, hc, hab, rfl⟩
  have hu : a⁻¹ * b ∈ (U : Set Q) := QuotientGroup.eq.mp hab
  exact ⟨(a⁻¹ * b) * c, Set.mul_mem_mul hu hc, by simp [mul_assoc]⟩

omit [IsTopologicalGroup Q] in
theorem dist_smul (hgen : Subgroup.closure C = ⊤) (g : Q) (x y : Vertex U) :
    (graph U C).dist (g • x) (g • y) = (graph U C).dist x y := by
  have hle (a : Q) (v w : Vertex U) : (graph U C).dist (a • v) (a • w) ≤ (graph U C).dist v w := by
    obtain ⟨p, hp⟩ := (connected U C hgen).exists_walk_length_eq_dist v w
    rw [← hp, ← SimpleGraph.Walk.length_map (actionHom U C a)]
    exact SimpleGraph.dist_le (p.map (actionHom U C a))
  exact le_antisymm (hle g x y) (by simpa using hle g⁻¹ (g • x) (g • y))

noncomputable def length (g : Q) : ℕ := (graph U C).dist (base U) (g • base U)

theorem continuous_length : Continuous (length U C) :=
  continuous_of_discreteTopology.comp (show Continuous (fun g : Q => g • base U) from
    continuous_smul.comp (continuous_id.prodMk continuous_const))

omit [IsTopologicalGroup Q] in
theorem length_inv (hgen : Subgroup.closure C = ⊤) (g : Q) : length U C g⁻¹ = length U C g := by
  unfold length
  rw [← dist_smul U C hgen g, smul_inv_smul, SimpleGraph.dist_comm]

omit [IsTopologicalGroup Q] in
theorem length_mul_le (hgen : Subgroup.closure C = ⊤) (g h : Q) :
    length U C (g * h) ≤ length U C g + length U C h := by
  unfold length
  rw [mul_smul, ← dist_smul U C hgen g (base U) (h • base U)]
  exact (connected U C hgen).dist_triangle

end Bost.Analytic.CosetGraph

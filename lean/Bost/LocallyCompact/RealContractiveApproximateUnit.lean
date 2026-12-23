module

public import Bost.LocallyCompact.RealRegularization
public import Mathlib.Topology.ApproximateUnit
public import Mathlib.Order.Filter.Bases.Basic

@[expose] public section

noncomputable section
open Filter Set
open scoped Classical Topology

namespace Bost.LocallyCompact

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [StarRing A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (ρ : A →⋆ₙₐ[ℝ] (H →L[ℝ] H)) (hρ : Isometry ρ)

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
include hρ in
theorem exists_real_represented_finiteApproximation (s : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : A, IsSelfAdjoint e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ s, ‖a * e - a‖ < ε ∧ ‖e * a - a‖ < ε := by
  let t := s ∪ s.image star
  have hClosed : IsClosed (ρ.range : Set (H →L[ℝ] H)) := hρ.isClosedEmbedding.isClosed_range
  obtain ⟨E, hE, hEStar, hEnorm, hApprox⟩ := exists_real_starSubalgebra_rightApproximation
    ρ.range hClosed t ρ (fun a _ => ρ.mem_range_self a) hε
  obtain ⟨e, rfl⟩ := (ρ.mem_range).mp hE
  have hn (a : A) : ‖ρ a‖ = ‖a‖ := hρ.norm_map_of_map_zero (map_zero ρ) a
  have hestar : IsSelfAdjoint e := by
    change star e = e
    apply hρ.injective
    rw [map_star, hEStar.star_eq]
  have hright (a : A) (ha : a ∈ t) : ‖a * e - a‖ < ε := by
    rw [← hn (a * e - a), map_sub, map_mul]
    exact hApprox a ha
  refine ⟨e, hestar, (hn e).ge.trans hEnorm, fun a ha => ⟨hright a (Finset.mem_union_left _ ha), ?_⟩⟩
  have haStar := hright (star a) (Finset.mem_union_right _ (Finset.mem_image_of_mem star ha))
  have hnormStar (b : A) : ‖star b‖ = ‖b‖ := by
    rw [← hn (star b), map_star, ← hn b]
    exact ContinuousLinearMap.adjoint.norm_map (ρ b)
  have hsym : star (e * a - a) = star a * e - star a := by
    rw [star_sub, star_mul, hestar.star_eq]
  rwa [← hsym, hnormStar] at haStar

private def approximantSet (p : Finset A × Set.Ioi (0 : ℝ)) : Set A :=
  {e | ‖e‖ ≤ 1 ∧ ∀ a ∈ p.1, ‖a * e - a‖ < (p.2 : ℝ) ∧ ‖e * a - a‖ < (p.2 : ℝ)}

omit [NormedSpace ℝ A] [StarRing A] [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem approximantSet_directed : Directed (· ≥ ·) (approximantSet (A := A)) := by
  intro p q
  let r : Finset A × Set.Ioi (0 : ℝ) := ⟨p.1 ∪ q.1,
    ⟨min p.2.val q.2.val, Set.mem_Ioi.mpr (lt_min (Set.mem_Ioi.mp p.2.property) (Set.mem_Ioi.mp q.2.property))⟩⟩
  refine ⟨r, ?_, ?_⟩
  · rintro e ⟨hn, he⟩
    refine ⟨hn, fun a ha => ?_⟩
    have h := he a (Finset.mem_union_left q.1 ha)
    exact ⟨h.1.trans_le (min_le_left _ _), h.2.trans_le (min_le_left _ _)⟩
  · rintro e ⟨hn, he⟩
    refine ⟨hn, fun a ha => ?_⟩
    have h := he a (Finset.mem_union_right p.1 ha)
    exact ⟨h.1.trans_le (min_le_right _ _), h.2.trans_le (min_le_right _ _)⟩

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
include hρ in
theorem exists_realApproximateUnit_of_isometricRepresentation :
    ∃ l : Filter A, l.IsApproximateUnit ∧ ∀ᶠ e in l, ‖e‖ ≤ 1 := by
  let l : Filter A := ⨅ p, 𝓟 (approximantSet p)
  let : Nonempty (Finset A × Set.Ioi (0 : ℝ)) := ⟨⟨∅, ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩⟩⟩
  have hBasis : l.HasBasis (fun _ => True) (approximantSet (A := A)) :=
    Filter.hasBasis_iInf_principal approximantSet_directed
  have hBot : NeBot l := hBasis.neBot_iff.mpr fun {p} _ => by
    obtain ⟨e, _, hn, he⟩ := exists_real_represented_finiteApproximation ρ hρ p.1
      (Set.mem_Ioi.mp p.2.property)
    exact ⟨e, hn, he⟩
  let : NeBot l := hBot
  refine ⟨l, ⟨?_, ?_⟩, ?_⟩
  · intro a
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hBasis.mem_of_mem (i := ({a}, ⟨ε, Set.mem_Ioi.mpr hε⟩)) trivial] with e he
    rw [dist_eq_norm]
    exact (he.2 a (Finset.mem_singleton_self a)).1
  · intro a
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hBasis.mem_of_mem (i := ({a}, ⟨ε, Set.mem_Ioi.mpr hε⟩)) trivial] with e he
    rw [dist_eq_norm]
    exact (he.2 a (Finset.mem_singleton_self a)).2
  · filter_upwards [hBasis.mem_of_mem (i := (∅, ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩)) trivial] with e he
    exact he.1

end Bost.LocallyCompact

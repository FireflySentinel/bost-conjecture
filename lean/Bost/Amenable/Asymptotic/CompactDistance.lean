module

public import Bost.Amenable.Asymptotic.QuasicentralUnit
public import Bost.Amenable.Asymptotic.RangeIdeal

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open OAI.Pureness

local notation "T" => Set.Ici (1 : ℝ)

variable {G J M : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M]
  {αJ : IsometricAction ℂ G J} {ι : J →⋆ₙₐ[ℂ] M} {S : Set M} [PartialOrder M] [StarOrderedRing M]
  (K : ClosedStarIdeal M) (hK : ∀ x, x ∈ K.ideal ↔ x ∈ range ι)
  (hι : Function.Injective ι) (v : QuasicentralUnit αJ ι S)

include hι in
omit [PartialOrder M] [StarOrderedRing M] in
theorem norm_unit_mul_sub_le (t : T) (z : M) : ‖ι (v.unit t) * z - z‖ ≤ 2 * ‖z‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)) le_rfl
  rw [NonUnitalStarAlgHom.norm_map ι hι]
  exact v.norm_le_one t

include hK hι
omit [PartialOrder M] [StarOrderedRing M]

theorem eventually_norm_unit_mul_sub_le (z : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖ι (v.unit t) * z - z‖ ≤ 2 * ‖K.quotientStarHom z‖ + ε := by
  obtain ⟨y, hy, hyn⟩ := K.quotient_norm_lt_rep (K.quotientStarHom z) (show 0 < ε / 4 by positivity)
  have hyz : z - y ∈ K.ideal := by
    rw [← K.quotientStarHom_eq_zero, map_sub, sub_eq_zero]
    exact hy.symm
  obtain ⟨k, hk⟩ := (hK _).mp hyz
  have hιc : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le ι x).trans_eq (one_mul _).symm
  have h := ((hιc.tendsto 0).comp (v.approximate k)).norm
  rw [map_zero, norm_zero] at h
  filter_upwards [h.eventually_le_const (show 0 < ε / 2 by positivity)] with t ht
  have e : ι (v.unit t) * z - z = (ι (v.unit t) * y - y) + ι (v.unit t * k - k) := by
    rw [map_sub, map_mul, hk, mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (norm_unit_mul_sub_le hι v t y).trans (mul_le_mul_of_nonneg_left hyn.le zero_le_two)
  refine (add_le_add h1 ht).trans_eq ?_
  ring

theorem eventually_norm_unit_mul_sub_le_of_isCompact (C : Set M) (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ C, ‖ι (v.unit t) * z - z‖ ≤ 2 * ‖K.quotientStarHom z‖ + ε := by
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded (ε / 8) (by positivity)
  have h : ∀ᶠ t in atTop, ∀ y ∈ F,
      ‖ι (v.unit t) * y - y‖ ≤ 2 * ‖K.quotientStarHom y‖ + ε / 2 :=
    hF.eventually_all.mpr fun y _ =>
      eventually_norm_unit_mul_sub_le K hK hι v y (by positivity)
  filter_upwards [h] with t ht z hz
  obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hcover hz)
  rw [Metric.mem_ball, dist_eq_norm] at hzy
  have e : ι (v.unit t) * z - z =
      (ι (v.unit t) * y - y) + (ι (v.unit t) * (z - y) - (z - y)) := by
    rw [mul_sub]
    abel
  have h1 := norm_unit_mul_sub_le hι v t (z - y)
  have h2 : ‖K.quotientStarHom y‖ ≤ ‖K.quotientStarHom z‖ + ε / 8 := by
    have h3 := norm_le_insert (K.quotientStarHom z) (K.quotientStarHom y)
    rw [← map_sub] at h3
    exact h3.trans (add_le_add le_rfl ((K.quotientMap_norm_le _).trans hzy.le))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ht y hyF) h1).trans ?_
  linarith

omit hK hι [PartialOrder M] [StarOrderedRing M] in
theorem eventually_norm_unit_commutator_le_of_isCompact (hι : Function.Injective ι)
    (C : Set M) (hC : IsCompact C) (hCS : C ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ C, ‖ι (v.unit t) * z - z * ι (v.unit t)‖ ≤ ε := by
  obtain ⟨F, hFC, hF, hcover⟩ := Metric.finite_approx_of_totallyBounded hC.totallyBounded (ε / 4)
    (by positivity)
  have h : ∀ᶠ t in atTop, ∀ y ∈ F, ‖ι (v.unit t) * y - y * ι (v.unit t)‖ ≤ ε / 2 := by
    refine hF.eventually_all.mpr fun y hy => ?_
    have h1 := (v.central y (hCS (hFC hy))).norm
    rw [norm_zero] at h1
    exact h1.eventually_le_const (by positivity)
  filter_upwards [h] with t ht z hz
  obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hcover hz)
  rw [Metric.mem_ball, dist_eq_norm] at hzy
  have hv : ‖ι (v.unit t)‖ ≤ 1 := by
    rw [NonUnitalStarAlgHom.norm_map ι hι]
    exact v.norm_le_one t
  have e : ι (v.unit t) * z - z * ι (v.unit t) = (ι (v.unit t) * y - y * ι (v.unit t)) +
      (ι (v.unit t) * (z - y) - (z - y) * ι (v.unit t)) := by
    rw [mul_sub, sub_mul]
    abel
  have h1 : ‖ι (v.unit t) * (z - y)‖ ≤ ‖z - y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have h2 : ‖(z - y) * ι (v.unit t)‖ ≤ ‖z - y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ht y hyF) ((norm_sub_le _ _).trans (add_le_add h1 h2))).trans ?_
  linarith

end Bost.Asymptotic

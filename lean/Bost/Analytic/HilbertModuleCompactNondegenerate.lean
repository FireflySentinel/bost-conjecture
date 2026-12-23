module

public import Bost.Analytic.KasparovCompactIdeal
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

@[expose] public section

noncomputable section
open Filter
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local instance compactNondegenerateOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance compactNondegenerateStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

private theorem norm_inner_cube (x : M.V) :
    ‖M.inner x x * (M.inner x x * M.inner x x)‖ = ‖M.inner x x‖ ^ 3 := by
  let b := M.inner x x
  have hb : IsSelfAdjoint b := M.inner_star x x
  have hc : ‖b*b‖ = ‖b‖^2 := by
    rw [pow_two, ← CStarRing.norm_self_mul_star, hb.star_eq]
  have hi : ‖b*(b*b)‖ ≤ ‖b‖ ^ 3 :=
    (norm_mul_le _ _).trans_eq (by rw [hc]; ring)
  apply le_antisymm hi
  by_cases hb0 : ‖b‖ = 0
  · simp [hb0]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0))
  have hEnds : ‖b‖ * ‖b‖^3 = ‖(b*b)*(b*b)‖ := by
    rw [show (b*b)*(b*b) = (b*b)*star (b*b) by rw [star_mul,hb.star_eq], CStarRing.norm_self_mul_star, hc]
    ring
  rw [hEnds, show (b*b)*(b*b) = b*(b*(b*b)) by simp only [mul_assoc]]
  exact norm_mul_le _ _

theorem norm_adjointableRankOne_self (x : M.V) : ‖M.adjointableRankOne x x‖ = ‖x‖^2 := by
  let R := M.adjointableRankOne x x
  let b := M.inner x x
  have hUpper : ‖R‖ ≤ ‖x‖^2 := by
    change ‖M.rankOne x x‖ ≤ _
    rw [pow_two]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro y
    rw [M.rankOne_apply]
    calc
      _ ≤ ‖M.inner x y‖ * ‖x‖ := M.right_bound _ _
      _ ≤ (‖x‖ * ‖y‖) * ‖x‖ := mul_le_mul_of_nonneg_right (M.inner_bound _ _) (norm_nonneg _)
      _ = _ := by ring
  have hb : IsSelfAdjoint b := M.inner_star x x
  have hAct : ‖R.val x‖ = ‖x‖^3 := by
    have hSq : ‖R.val x‖^2 = (‖x‖^3)^2 := calc
      _ = ‖M.inner (M.right b x) (M.right b x)‖ := (M.inner_norm _).symm
      _ = ‖b*(b*b)‖ := by rw [M.inner_right_left, M.inner_right, hb.star_eq]
      _ = ‖b‖^3 := M.norm_inner_cube x
      _ = (‖x‖^3)^2 := by
        rw [M.inner_norm x]
        ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hSq
  apply le_antisymm hUpper
  by_cases hx : x = 0
  · simp [hx]
  have hxpos := norm_pos_iff.mpr hx
  exact le_of_mul_le_mul_left (by
    calc
      ‖x‖ * ‖x‖^2 = ‖R.val x‖ := by rw [hAct]; ring
      _ ≤ ‖R‖ * ‖x‖ := R.val.le_opNorm x
      _ = _ := mul_comm _ _) hxpos

theorem tendsto_compactApproximateUnit_apply (u : ℕ → D)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (x : M.V)
    (hApprox : Tendsto (fun n => ‖(1-u n)*M.adjointableRankOne x x‖) atTop (𝓝 0)) : Tendsto (fun n => (u n).val x) atTop (𝓝 x) := by
  have hBound (n : ℕ) : ‖x-(u n).val x‖^2 ≤ ‖(1-u n)*M.adjointableRankOne x x‖ := by
    let v := 1-u n
    have hv₀ : 0 ≤ v := sub_nonneg.mpr (hu n).2
    have hv₁ : v ≤ 1 := sub_le_self _ (hu n).1
    have hv : star v = v := (IsSelfAdjoint.of_nonneg hv₀).star_eq
    have hn : ‖v‖ ≤ 1 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg hv₁ hv₀).trans
      (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
    change ‖v.val x‖^2 ≤ _
    have he : M.adjointableRankOne (v.val x) (v.val x) = v*M.adjointableRankOne x x*v := by
      apply Subtype.ext
      change M.rankOne (v.val x) (v.val x) = (v.val * M.rankOne x x) * v.val
      rw [M.adjointable_mul_rankOne, M.rankOne_mul_adjointable, hv]
    rw [← M.norm_adjointableRankOne_self, he]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (mul_one _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSq := squeeze_zero' (Eventually.of_forall fun n => sq_nonneg ‖x-(u n).val x‖)
    (Eventually.of_forall hBound) hApprox
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using hRoot

theorem tendsto_contraction_apply_of_denseRange {V : Type*} (v : V → M.V) (hv : DenseRange v)
    (T : ℕ → D) (hT : ∀ n, ‖T n‖ ≤ 1)
    (h : ∀ j, Tendsto (fun n => (T n).val (v j)) atTop (𝓝 (v j))) (x : M.V) :
    Tendsto (fun n => (T n).val x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hv x (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h j) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hOp : dist ((T n).val x) ((T n).val (v j)) ≤ dist x (v j) := by
    rw [dist_eq_norm,dist_eq_norm, ← map_sub]
    exact ((T n).val.le_opNorm (x-v j)).trans
      ((mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)).trans_eq (one_mul _))
  have hFirst := dist_triangle ((T n).val x) ((T n).val (v j)) x
  have hSecond := dist_triangle ((T n).val (v j)) (v j) x
  rw [dist_comm (v j) x] at hSecond
  linarith [hN n hn]

end Bost.Analytic.HilbertModule

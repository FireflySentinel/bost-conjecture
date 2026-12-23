module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.LocallyCompact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "End" => (H →L[ℝ] H)

theorem re_inner_finset_adjointSquares {ι : Type*} (s : Finset ι) (a : ι → End) (x : H) :
    ⟪(∑ i ∈ s, star (a i) * a i) x, x⟫_ℝ = ∑ i ∈ s, ‖a i x‖ ^ 2 := by
  rw [sum_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  exact (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (a i) x).symm

theorem norm_sq_finset_adjointSquares_le {ι : Type*} (s : Finset ι) (a : ι → End) (x : H) :
    ‖(∑ i ∈ s, star (a i) * a i) x‖ ^ 2 ≤
      ((s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2) * ⟪(∑ i ∈ s, star (a i) * a i) x, x⟫_ℝ := by
  rw [re_inner_finset_adjointSquares, sum_apply]
  calc
    _ ≤ (∑ i ∈ s, ‖(star (a i) * a i) x‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖(star (a i) * a i) x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (∑ j ∈ s, ‖a j‖ ^ 2) * ‖a i x‖ ^ 2 := by
      gcongr with i hi
      calc
        _ ≤ (‖a i‖ * ‖a i x‖) ^ 2 := by
          gcongr
          change ‖adjoint (a i) (a i x)‖ ≤ ‖a i‖ * ‖a i x‖
          rw [← (adjoint (𝕜 := ℝ) (E := H) (F := H)).norm_map (a i)]
          exact (adjoint (a i)).le_opNorm (a i x)
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

omit [CompleteSpace H] in
theorem norm_real_neumann_regularization_lt_one (b : End) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε)
    (hpos : ∀ x : H, 0 ≤ ⟪b x, x⟫_ℝ) (hb : ∀ x : H, ‖b x‖ ^ 2 ≤ m * ⟪b x, x⟫_ℝ) :
    ‖(m + ε)⁻¹ • (m • (1 : End) - b)‖ < 1 := by
  have hme : 0 < m + ε := by positivity
  have he : ‖m • (1 : End) - b‖ ≤ m := by
    apply ContinuousLinearMap.opNorm_le_bound _ hm
    intro x
    change ‖m • x - b x‖ ≤ m * ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, real_inner_smul_left,
      real_inner_comm (b x) x]
    nlinarith [mul_nonneg hm (hpos x), hb x]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hme)]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hme.le)).trans_lt <| by
    rw [inv_mul_lt_one₀ hme]
    linarith

omit [CompleteSpace H] in
theorem norm_real_regularization_estimates (b : End) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ x : H, 0 ≤ ⟪b x, x⟫_ℝ) (x : H) :
    ‖b x‖ ≤ ‖b x + ε • x‖ ∧ ε * ‖x‖ ≤ ‖b x + ε • x‖ := by
  constructor <;> apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <;>
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε] <;>
    nlinarith [mul_nonneg hε.le (hpos x), sq_nonneg ‖b x‖, sq_nonneg (ε * ‖x‖)]

theorem exists_real_contractive_regularization (S : NonUnitalSubalgebra ℝ End)
    (hS : IsClosed (S : Set End)) (b : End) (hbS : b ∈ S) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε)
    (hbstar : IsSelfAdjoint b) (hpos : ∀ x : H, 0 ≤ ⟪b x, x⟫_ℝ)
    (hb : ∀ x : H, ‖b x‖ ^ 2 ≤ m * ⟪b x, x⟫_ℝ) :
    ∃ e ∈ S, IsSelfAdjoint e ∧ ‖e‖ ≤ 1 ∧ ∀ a : End,
      (∀ x : H, ‖a x‖ ^ 2 ≤ ⟪b x, x⟫_ℝ) → ‖a * e - a‖ ≤ Real.sqrt ε := by
  let t : ℝ := (m + ε)⁻¹
  let z : End := t • (m • (1 : End) - b)
  have hme : 0 < m + ε := by positivity
  have hz : ‖z‖ < 1 := norm_real_neumann_regularization_lt_one b hm hε hpos hb
  let u := Units.oneSub z hz
  let r : End := t • (↑u⁻¹ : End)
  let e := b * r
  have ht : (m + ε) * t = 1 := mul_inv_cancel₀ hme.ne'
  have hscale : (m + ε) • (1 - z) = b + ε • (1 : End) := by
    change (m + ε) • (1 - t • (m • (1 : End) - b)) = b + ε • (1 : End)
    rw [smul_sub, smul_smul, ht, one_smul, add_smul]
    abel
  have hr : (b + ε • (1 : End)) * r = 1 := by
    change (b + ε • (1 : End)) * (t • (↑u⁻¹ : End)) = 1
    rw [← hscale, smul_mul_assoc, mul_smul_comm, smul_smul, ht, one_smul, ← Units.val_oneSub z hz]
    change (u : End) * (↑u⁻¹ : End) = 1
    simp
  have hr' : r * (b + ε • (1 : End)) = 1 := by
    change (t • (↑u⁻¹ : End)) * (b + ε • (1 : End)) = 1
    rw [← hscale, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm t, ht, one_smul, ← Units.val_oneSub z hz]
    change (↑u⁻¹ : End) * (u : End) = 1
    simp
  have hrstar : star r = r := by
    have hstar : star r * (b + ε • (1 : End)) = 1 := by
      simpa only [star_mul, star_add, star_smul, hbstar.star_eq, star_trivial, star_one] using congrArg star hr
    rw [← mul_one (star r), ← hr, ← mul_assoc, hstar, one_mul]
  have heStar : IsSelfAdjoint e := by
    have hc : b * r = r * b := by
      apply add_right_cancel (b := ε • r)
      calc
        b * r + ε • r = (b + ε • (1 : End)) * r := by rw [add_mul, smul_mul_assoc, one_mul]
        _ = r * (b + ε • (1 : End)) := hr.trans hr'.symm
        _ = r * b + ε • r := by rw [mul_add, mul_smul_comm ε r (1 : End), mul_one]
    change star (b * r) = b * r
    rw [star_mul, hrstar, hbstar.star_eq, hc]
  have hru : (↑u⁻¹ : End) = ∑' n : ℕ, z ^ n := rfl
  have hzMul {y : End} (hy : y ∈ S) : y * z ∈ S := by
    change y * (t • (m • (1 : End) - b)) ∈ S
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one]
    exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hy) (S.mul_mem hy hbS))
  have hpow (n : ℕ) : b * z ^ n ∈ S := by
    induction n with
    | zero => simpa using hbS
    | succ n hn => simpa only [pow_succ, ← mul_assoc] using hzMul hn
  have heS : e ∈ S := by
    change b * (t • (↑u⁻¹ : End)) ∈ S
    rw [mul_smul_comm, hru, ← (summable_geometric_of_norm_lt_one hz).tsum_mul_left]
    exact S.smul_mem _ (hS.mem_of_tendsto ((summable_geometric_of_norm_lt_one hz).mul_left b).hasSum
      (Filter.Eventually.of_forall fun s => S.sum_mem (fun n _ => hpow n)))
  have hrx (x : H) : b (r x) + ε • r x = x := by
    exact congrArg (fun T : End => T x) hr
  have heNorm (x : H) : ‖e x‖ ≤ ‖x‖ := by
    have h := (norm_real_regularization_estimates b hε hpos (r x)).1
    rw [hrx] at h
    exact h
  have hrNorm (x : H) : ε * ‖r x‖ ≤ ‖x‖ := by
    have h := (norm_real_regularization_estimates b hε hpos (r x)).2
    rwa [hrx] at h
  refine ⟨e, heS, heStar, ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using heNorm x), ?_⟩
  intro a ha
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg ε)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hax : (a * e - a) x = -(ε • a (r x)) := by
    change a (b (r x)) - a x = _
    calc
      _ = a (b (r x)) - a (b (r x) + ε • r x) :=
        congrArg (fun v : H => a (b (r x)) - a v) (hrx x).symm
      _ = _ := by rw [map_add, map_smul, sub_add_cancel_left]
  have hbound : ε * (‖e x‖ * ‖r x‖) ≤ ‖x‖ ^ 2 := by
    rw [mul_left_comm, sq]
    exact mul_le_mul (heNorm x) (hrNorm x) (by positivity) (norm_nonneg _)
  rw [hax, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow, mul_pow, Real.sq_sqrt hε.le]
  calc
    ε ^ 2 * ‖a (r x)‖ ^ 2 ≤ ε ^ 2 * ⟪b (r x), r x⟫_ℝ :=
      mul_le_mul_of_nonneg_left (ha (r x)) (sq_nonneg ε)
    _ ≤ ε ^ 2 * (‖e x‖ * ‖r x‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg ε)
    _ ≤ ε * ‖x‖ ^ 2 := by
      rw [sq ε, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound hε.le

theorem exists_real_starSubalgebra_rightApproximation (S : NonUnitalStarSubalgebra ℝ End)
    (hS : IsClosed (S : Set End)) {ι : Type*} (s : Finset ι) (a : ι → End)
    (ha : ∀ i ∈ s, a i ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e ∈ S, IsSelfAdjoint e ∧ ‖e‖ ≤ 1 ∧ ∀ i ∈ s, ‖a i * e - a i‖ < δ := by
  let b := ∑ i ∈ s, star (a i) * a i
  let m : ℝ := (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2
  have hbS : b ∈ S.toNonUnitalSubalgebra := S.sum_mem (fun i hi => S.mul_mem (S.star_mem' (ha i hi)) (ha i hi))
  have hbstar : IsSelfAdjoint b := by
    change star b = b
    simp only [b, star_sum, star_mul, star_star]
  have hpos (x : H) : 0 ≤ ⟪b x, x⟫_ℝ := by
    rw [re_inner_finset_adjointSquares]
    positivity
  obtain ⟨e, heS, heStar, heNorm, he⟩ := exists_real_contractive_regularization S.toNonUnitalSubalgebra
    hS b hbS (m := m) (ε := (δ / 2) ^ 2) (by positivity) (by positivity)
    hbstar hpos (norm_sq_finset_adjointSquares_le s a)
  refine ⟨e, heS, heStar, heNorm, fun i hi => (he (a i) (fun x => ?_)).trans_lt ?_⟩
  · rw [re_inner_finset_adjointSquares]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖a j x‖) hi
  · rw [Real.sqrt_sq (half_pos hδ).le]
    exact half_lt_self hδ

end Bost.LocallyCompact

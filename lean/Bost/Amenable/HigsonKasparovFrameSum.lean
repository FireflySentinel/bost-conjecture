module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (x y : ι → R) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ ‖∑ i ∈ s, x i * star (x i)‖ * ‖∑ i ∈ s, star (y i) * y i‖ := by
  set a := ∑ i ∈ s, x i * star (x i) with ha
  set b := ∑ i ∈ s, star (y i) * y i with hb
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have key (t : ℝ) (ht : 0 < t) (z : R) (hz : z = ∑ i ∈ s, x i * y i) :
      (2 * t) • (star z * z) ≤ ‖a‖ • (star z * z) + (t ^ 2) • b := by
    have h1 : 0 ≤ ∑ i ∈ s, star (star (x i) * z - (t : ℝ) • y i) *
        (star (x i) * z - (t : ℝ) • y i) :=
      Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
    have h2 : ∑ i ∈ s, star (star (x i) * z - (t : ℝ) • y i) *
          (star (x i) * z - (t : ℝ) • y i) =
        star z * a * z - t • (star z * z) - t • (star z * z) + (t ^ 2) • b := by
      have h3 (i : ι) : star (star (x i) * z - (t : ℝ) • y i) *
            (star (x i) * z - (t : ℝ) • y i) =
          star z * (x i * star (x i)) * z - t • (star z * (x i * y i)) -
            t • (star (x i * y i) * z) + (t ^ 2) • (star (y i) * y i) := by
        rw [star_sub, star_smul, star_trivial t, star_mul, star_star, star_mul]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_two,
          mul_assoc]
        abel
      simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum, ← star_sum, ← ha, ← hb, ← hz]
    have h4 : star z * a * z ≤ ‖a‖ • (star z * z) :=
      CStarAlgebra.star_left_conjugate_le_norm_smul (a := z) (b := a)
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ => mul_star_self_nonneg _))
    rw [h2] at h1
    have h5 : t • (star z * z) + t • (star z * z) ≤ star z * a * z + (t ^ 2) • b := by
      rw [← sub_nonneg]
      convert h1 using 1
      abel
    rw [two_mul, add_smul]
    exact h5.trans (add_le_add h4 le_rfl)
  set z := ∑ i ∈ s, x i * y i with hz
  have hn (t : ℝ) (ht : 0 < t) : 2 * t * ‖z‖ ^ 2 ≤ ‖a‖ * ‖z‖ ^ 2 + t ^ 2 * ‖b‖ := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg (key t ht z hz)
      (smul_nonneg (by positivity) (star_mul_self_nonneg z))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), CStarRing.norm_star_mul_self,
      ← pow_two] at h
    refine h.trans ((norm_add_le _ _).trans_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (sq_nonneg t), CStarRing.norm_star_mul_self, ← pow_two]
  rcases eq_or_lt_of_le (norm_nonneg a) with h0 | h0
  · have h1 : ‖z‖ ^ 2 ≤ 0 := by
      by_contra h
      have h2 : 0 < ‖z‖ ^ 2 := not_le.mp h
      have h3 := hn (‖z‖ ^ 2 / (‖b‖ + 1)) (div_pos h2 (by positivity))
      rw [← h0, zero_mul, zero_add] at h3
      set t := ‖z‖ ^ 2 / (‖b‖ + 1) with ht
      have h4 : t * (‖b‖ + 1) = ‖z‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
      have h5 : 0 < t := div_pos h2 (by positivity)
      nlinarith [mul_pos h5 h5, norm_nonneg b]
    rw [← h0, zero_mul]
    exact h1
  have h := hn ‖a‖ h0
  have h1 : ‖a‖ * ‖z‖ ^ 2 ≤ ‖a‖ * (‖a‖ * ‖b‖) := by nlinarith
  exact le_of_mul_le_mul_left h1 h0

structure RowFrame (Z : ℕ → R) : Prop where
  le_one (s : Finset ℕ) : ∑ n ∈ s, Z n * star (Z n) ≤ 1

variable {Z : ℕ → R} (hZ : RowFrame Z) (Q : R) (hQ : star Q = Q) (hQQ : Q * Q = Q)

def frameUnit (Z : ℕ → R) (N : ℕ) : R := ∑ n ∈ Finset.range N, Z n * star (Z n)

def frameCompression (Z : ℕ → R) (Q : R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range N, Z n * Q * star (Z n)

omit [PartialOrder R] [StarOrderedRing R] in
theorem frameUnit_star (N : ℕ) : star (frameUnit Z N) = frameUnit Z N := by
  simp only [frameUnit, star_sum, star_mul, star_star]

include hQ in
omit [PartialOrder R] [StarOrderedRing R] in
theorem frameCompression_star (N : ℕ) :
    star (frameCompression Z Q N) = frameCompression Z Q N := by
  simp only [frameCompression, star_sum, star_mul, star_star, hQ, mul_assoc]

include hQ hQQ in
theorem projection_le_one : Q ≤ 1 := by
  have h : 0 ≤ star (1 - Q) * (1 - Q) := star_mul_self_nonneg _
  rw [star_sub, star_one, hQ, sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero,
    sub_nonneg] at h
  exact h

include hZ hQ hQQ in
theorem norm_frameCompression_le (N : ℕ) : ‖frameCompression Z Q N‖ ≤ 1 := by
  have h0 : 0 ≤ frameCompression Z Q N := by
    refine Finset.sum_nonneg fun n _ => ?_
    have h : Z n * Q * star (Z n) = (Z n * Q) * star (Z n * Q) := by
      rw [star_mul, hQ, ← mul_assoc, mul_assoc (Z n) Q Q, hQQ]
    rw [h]
    exact mul_star_self_nonneg _
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr ?_
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hZ.le_one (Finset.range N))
  have h := star_right_conjugate_le_conjugate (projection_le_one Q hQ hQQ) (Z n)
  rwa [mul_one] at h

include hZ in
theorem norm_row_le (s : Finset ℕ) (c : R) :
    ‖∑ n ∈ s, (c * Z n) * star (c * Z n)‖ ≤ ‖c‖ ^ 2 := by
  have h0 : 0 ≤ ∑ n ∈ s, (c * Z n) * star (c * Z n) :=
    Finset.sum_nonneg fun n _ => mul_star_self_nonneg _
  have h1 : ∑ n ∈ s, (c * Z n) * star (c * Z n) = c * (∑ n ∈ s, Z n * star (Z n)) * star c := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by simp only [star_mul, mul_assoc]
  have h2 : ∑ n ∈ s, (c * Z n) * star (c * Z n) ≤ c * star c := by
    rw [h1]
    have h := star_right_conjugate_le_conjugate (hZ.le_one s) c
    rwa [mul_one] at h
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h0).trans_eq ?_
  rw [CStarRing.norm_self_mul_star, pow_two]

include hQ hQQ in
theorem norm_column_le (s : Finset ℕ) (c : R) :
    ‖∑ n ∈ s, star (Q * (star (Z n) * c) - (star (Z n) * c) * Q) *
      (Q * (star (Z n) * c) - (star (Z n) * c) * Q)‖ ≤
    2 * (‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ +
      ‖∑ n ∈ s, star (star (Z n) * c * Q) * (star (Z n) * c * Q)‖) := by
  set u := fun n => Q * (star (Z n) * c) with hu
  set w := fun n => (star (Z n) * c) * Q with hw
  have h0 : 0 ≤ ∑ n ∈ s, star (u n - w n) * (u n - w n) :=
    Finset.sum_nonneg fun n _ => star_mul_self_nonneg _
  have h1 (n : ℕ) : star (u n - w n) * (u n - w n) ≤
      (2 : ℝ) • (star (u n) * u n + star (w n) * w n) := by
    have h := star_mul_self_nonneg (u n + w n)
    have h2 : (2 : ℝ) • (star (u n) * u n + star (w n) * w n) - star (u n - w n) * (u n - w n) =
        star (u n + w n) * (u n + w n) := by
      rw [star_sub, star_add, two_smul]
      noncomm_ring
    rw [← sub_nonneg, h2]
    exact h
  have h3 (n : ℕ) : star (u n) * u n ≤
      star (star (Z n) * c) * (star (Z n) * c) := by
    have h := star_left_conjugate_le_conjugate (projection_le_one Q hQ hQQ) (star (Z n) * c)
    have h2 : star (u n) * u n = star (star (Z n) * c) * Q * (star (Z n) * c) := by
      simp only [hu, star_mul, hQ, mul_assoc]
      rw [← mul_assoc Q Q, hQQ]
    rw [h2]
    rwa [mul_one] at h
  have h4 : ∑ n ∈ s, star (u n - w n) * (u n - w n) ≤
      (2 : ℝ) • (∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c) +
        ∑ n ∈ s, star (w n) * w n) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_le_sum fun n _ => (h1 n).trans ?_
    exact smul_le_smul_of_nonneg_left (add_le_add (h3 n) le_rfl) (by norm_num)
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h4 h0).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

def leftTerm (Z : ℕ → R) (Q c : R) (n : ℕ) : R :=
  (c * Z n) * (Q * star (Z n) - star (Z n) * Q)

def rightTerm (Z : ℕ → R) (Q c : R) (n : ℕ) : R :=
  Z n * (Q * (star (Z n) * c) - (star (Z n) * c) * Q)

omit [PartialOrder R] [StarOrderedRing R] in
theorem mul_frameCompression (c : R) (N : ℕ) :
    c * frameCompression Z Q N = c * frameUnit Z N * Q + ∑ n ∈ Finset.range N, leftTerm Z Q c n := by
  simp only [frameCompression, frameUnit, leftTerm, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  noncomm_ring

omit [PartialOrder R] [StarOrderedRing R] in
theorem frameCompression_mul (c : R) (N : ℕ) :
    frameCompression Z Q N * c = frameUnit Z N * c * Q + ∑ n ∈ Finset.range N, rightTerm Z Q c n := by
  simp only [frameCompression, frameUnit, rightTerm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  noncomm_ring

include hZ in
theorem norm_frameUnit_le (s : Finset ℕ) : ‖∑ n ∈ s, Z n * star (Z n)‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _)).mpr (hZ.le_one s)

include hQ hQQ in
theorem norm_projection_le_one : ‖Q‖ ≤ 1 := by
  have h0 : 0 ≤ Q := by
    have h := star_mul_self_nonneg Q
    rwa [hQ, hQQ] at h
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr (projection_le_one Q hQ hQQ)

include hQ hQQ in
theorem norm_column_sum_le (s : Finset ℕ) (c : R) {β : ℝ}
    (hβ : ‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ ≤ β) :
    ‖∑ n ∈ s, star (Q * (star (Z n) * c) - (star (Z n) * c) * Q) *
      (Q * (star (Z n) * c) - (star (Z n) * c) * Q)‖ ≤ 4 * β := by
  have h1 : ∑ n ∈ s, star (star (Z n) * c * Q) * (star (Z n) * c * Q) =
      star Q * (∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)) * Q := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by simp only [star_mul, mul_assoc]
  have h2 : ‖∑ n ∈ s, star (star (Z n) * c * Q) * (star (Z n) * c * Q)‖ ≤ β := by
    rw [h1]
    have hQn := norm_projection_le_one Q hQ hQQ
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_star]
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
    have h3 : ‖Q‖ * ‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ ≤ 1 * β :=
      mul_le_mul hQn hβ (norm_nonneg _) zero_le_one
    refine (mul_le_mul h3 hQn (norm_nonneg _) (by rw [one_mul]; exact hβ0)).trans_eq ?_
    ring
  refine (norm_column_le Q hQ hQQ s c).trans ?_
  linarith

include hZ hQ hQQ in
theorem norm_leftTerm_sum_sq (s : Finset ℕ) (c : R) {α : ℝ}
    (hα : ‖∑ n ∈ s, (c * Z n) * star (c * Z n)‖ ≤ α) :
    ‖∑ n ∈ s, leftTerm Z Q c n‖ ^ 2 ≤ α * 4 := by
  refine (norm_sum_mul_sq_le s (fun n => c * Z n)
    (fun n => Q * star (Z n) - star (Z n) * Q)).trans ?_
  have h := norm_column_sum_le Q hQ hQQ s 1 (β := 1) (by
    simp only [mul_one, star_star]
    exact norm_frameUnit_le hZ s)
  simp only [mul_one] at h
  exact mul_le_mul hα h (norm_nonneg _) ((norm_nonneg _).trans hα)

include hZ hQ hQQ in
theorem norm_rightTerm_sum_sq (s : Finset ℕ) (c : R) {β : ℝ}
    (hβ : ‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ ≤ β) :
    ‖∑ n ∈ s, rightTerm Z Q c n‖ ^ 2 ≤ 4 * β := by
  refine (norm_sum_mul_sq_le s Z
    (fun n => Q * (star (Z n) * c) - (star (Z n) * c) * Q)).trans ?_
  have h := norm_column_sum_le Q hQ hQQ s c hβ
  refine (mul_le_mul (norm_frameUnit_le hZ s) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

include hZ in
theorem sum_disjoint_le (N : ℕ) (s : Finset ℕ) (h : Disjoint s (Finset.range N)) :
    ∑ n ∈ s, Z n * star (Z n) ≤ 1 - frameUnit Z N := by
  rw [le_sub_iff_add_le, frameUnit, ← Finset.sum_union h]
  exact hZ.le_one _

include hZ in
theorem norm_row_tail_le (N : ℕ) (s : Finset ℕ) (h : Disjoint s (Finset.range N)) (c : R) :
    ‖∑ n ∈ s, (c * Z n) * star (c * Z n)‖ ≤ ‖c - c * frameUnit Z N‖ * ‖c‖ := by
  have h0 : 0 ≤ ∑ n ∈ s, (c * Z n) * star (c * Z n) :=
    Finset.sum_nonneg fun n _ => mul_star_self_nonneg _
  have h1 : ∑ n ∈ s, (c * Z n) * star (c * Z n) = c * (∑ n ∈ s, Z n * star (Z n)) * star c := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by simp only [star_mul, mul_assoc]
  have h2 : ∑ n ∈ s, (c * Z n) * star (c * Z n) ≤ c * (1 - frameUnit Z N) * star c := by
    rw [h1]
    exact star_right_conjugate_le_conjugate (sum_disjoint_le hZ N s h) c
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h0).trans ?_
  rw [mul_sub, mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [norm_star])

include hZ in
theorem norm_column_tail_le (N : ℕ) (s : Finset ℕ) (h : Disjoint s (Finset.range N)) (c : R) :
    ‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ ≤ ‖c - frameUnit Z N * c‖ * ‖c‖ := by
  have h1 : ‖∑ n ∈ s, star (star (Z n) * c) * (star (Z n) * c)‖ =
      ‖∑ n ∈ s, (star c * Z n) * star (star c * Z n)‖ := by
    congr 1
    exact Finset.sum_congr rfl fun n _ => by simp only [star_mul, star_star, mul_assoc]
  rw [h1]
  refine (norm_row_tail_le hZ N s h (star c)).trans_eq ?_
  have h2 : star c - star c * frameUnit Z N = star (c - frameUnit Z N * c) := by
    rw [star_sub, star_mul, frameUnit_star]
  rw [h2, norm_star, norm_star]

include hZ hQ hQQ in
theorem summable_leftTerm (c : R)
    (h : Tendsto (fun N => c * frameUnit Z N) atTop (𝓝 c)) : Summable (leftTerm Z Q c) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have ht : Tendsto (fun N => ‖c - c * frameUnit Z N‖ * ‖c‖ * 4) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := c)).sub h).norm.mul_const (‖c‖ * 4)
    rw [sub_self, norm_zero, zero_mul] at h1
    exact h1.congr fun N => (mul_assoc _ _ _).symm
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const (pow_pos hε 2)).exists
  refine ⟨Finset.range N, fun s hs => ?_⟩
  have h1 := norm_leftTerm_sum_sq hZ Q hQ hQQ s c (norm_row_tail_le hZ N s hs c)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt hN)

include hZ hQ hQQ in
theorem summable_rightTerm (c : R)
    (h : Tendsto (fun N => frameUnit Z N * c) atTop (𝓝 c)) : Summable (rightTerm Z Q c) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have ht : Tendsto (fun N => 4 * (‖c - frameUnit Z N * c‖ * ‖c‖)) atTop (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := c)).sub h).norm.mul_const ‖c‖).const_mul 4
    rwa [sub_self, norm_zero, zero_mul, mul_zero] at h1
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const (pow_pos hε 2)).exists
  refine ⟨Finset.range N, fun s hs => ?_⟩
  have h1 := norm_rightTerm_sum_sq hZ Q hQ hQQ s c (norm_column_tail_le hZ N s hs c)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt hN)

include hZ hQ hQQ in
theorem norm_tsum_leftTerm (c : R) (h : Summable (leftTerm Z Q c)) :
    ‖∑' n, leftTerm Z Q c n‖ ≤ 2 * ‖c‖ := by
  refine le_of_tendsto' h.hasSum.norm fun s => ?_
  have h1 := norm_leftTerm_sum_sq hZ Q hQ hQQ s c (norm_row_le hZ s c)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans_eq ?_)
  ring

omit [PartialOrder R] [StarOrderedRing R] in
theorem tendsto_mul_frameCompression (c : R)
    (h : Tendsto (fun N => c * frameUnit Z N) atTop (𝓝 c))
    (hs : Summable (leftTerm Z Q c)) :
    Tendsto (fun N => c * frameCompression Z Q N) atTop
      (𝓝 (c * Q + ∑' n, leftTerm Z Q c n)) := by
  simp only [mul_frameCompression]
  exact (h.mul_const Q).add hs.hasSum.tendsto_sum_nat

omit [PartialOrder R] [StarOrderedRing R] in
theorem tendsto_frameCompression_mul (c : R)
    (h : Tendsto (fun N => frameUnit Z N * c) atTop (𝓝 c))
    (hs : Summable (rightTerm Z Q c)) :
    Tendsto (fun N => frameCompression Z Q N * c) atTop
      (𝓝 (c * Q + ∑' n, rightTerm Z Q c n)) := by
  simp only [frameCompression_mul]
  exact (h.mul_const Q).add hs.hasSum.tendsto_sum_nat

end Bost.Amenable.HigsonKasparov.ProperExtension

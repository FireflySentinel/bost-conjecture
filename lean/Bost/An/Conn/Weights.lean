module

public import Bost.An.Conn.Iterate

@[expose] public section

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type*} [Group H] {b : ℤ → H} {T : Finset ℤ} {E : ℝ → ℝ}
  {B d t : ℝ} {φ : H → ℝ} {v : Path}

omit [Group H] in
theorem ev_le (hp : ∀ h, |φ h| ≤ B) {P : H →₀ ℝ} (hP : IsProb P) : |ev φ P| ≤ B := by
  change |lin φ P| ≤ B
  exact abs_le.mpr ⟨(lin_const hP (-B)).symm.le.trans (lin_mono hP fun x _ => (abs_le.mp (hp x)).1),
    (lin_mono (b := fun _ => B) hP fun x _ => (abs_le.mp (hp x)).2).trans (lin_const hP _).le⟩

omit [Group H] in
theorem weighted_step_le (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ h, |φ h| ≤ B) (u : ℝ) :
    |∑ i ∈ T, E (u-v i) * (φ (b i) - φ (b (i+1)))| ≤ 2*B := by
  have he := ev_avg hb φ E v u
  rw [finsum_eq_sum_of_support_subset _ (s := T)] at he
  · rw [
      (show ∑ i ∈ T, E (u-v i) * (φ (b i) - φ (b (i+1))) =
        φ (bL b) - ev φ (avg E v b u) by linarith)]
    exact (abs_sub _ _).trans ((add_le_add (hp _) (ev_le hp (avg_prob hb hE hv _))).trans (by linarith))
  · exact fun i hi => hT i fun he => hi (by simp [he])

omit [Group H] in
theorem time_weight_le (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ h, |φ h| ≤ B) (k : ℕ) (u : ℝ) :
    |∑ i ∈ T, iteratedDeriv k (cv d E) (u-v i) * (φ (b i) - φ (b (i+1)))| ≤
      2 * Cmu k * (d⁻¹)^k * B := by
  let J := fun i => φ (b i) - φ (b (i+1))
  let f := iteratedDeriv k (mo d)
  have hi : Integrable f := mo_iter_integrable hd _
  have hj (i : ℤ) : Integrable fun x => f x * E (u-v i-x) * J i :=
    (hE.mul_int hi _).mul_const _
  have he (i : ℤ) : iteratedDeriv k (cv d E) (u-v i) * (φ (b i) - φ (b (i+1))) =
      ∫ x, f x * E (u-v i-x) * J i := by
    rw [integral_mul_const,cv_iter hd hE.locInt]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_finsetSum _ (fun i _ => hj i)).abs (hi.abs.mul_const (2*B)) ?_).trans ?_)
  · intro x
    simp only [show ∀ i : ℤ, u-v i-x = u-x-v i by intro i; ring, mul_assoc,← Finset.mul_sum,abs_mul]
    exact mul_le_mul_of_nonneg_left (weighted_step_le hb hv hE hT hp (u-x)) (abs_nonneg _)
  · unfold f
    rw [integral_mul_const, mo_iter_int hd]
    exact le_of_eq (by ring)

theorem slope_prod_abs (l : List Axis) (i : ℤ) : |(l.map (fun a => slope a i)).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ih).trans ?_
    cases a with
    | none => simp [slope]
    | some j => by_cases h : i = j <;> simp [slope,h]

theorem coeff_weight_le (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ h, |φ h| ≤ B) (l : List Axis) (u : ℝ) :
    |∑ i ∈ T, coeff (cv d E) l i v u * (φ (b i) - φ (b (i+1)))| ≤
      2 * Cmu l.length * (d⁻¹)^l.length * B := by
  have hB := (abs_nonneg _).trans (hp 1)
  have hc := Cmu_nonneg l.length
  by_cases h : ∃ j : ℤ, some j ∈ l
  · obtain ⟨j,hj⟩ := h
    have hz (i : ℤ) (hi : i ≠ j) : coeff (cv d E) l i v u = 0 := by
      have he : (0:ℝ) ∈ l.map (fun a => slope a i) :=
        List.mem_map.mpr ⟨some j,hj,by simp [slope,hi]⟩
      simp [coeff,List.prod_eq_zero he]
    by_cases ht : j ∈ T
    · rw [Finset.sum_eq_single_of_mem j ht (fun i _ hi => by rw [hz i hi,zero_mul])]
      rw [coeff,abs_mul,abs_mul,abs_neg]
      refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (slope_prod_abs l j))
        ((abs_sub _ _).trans (add_le_add (hp _) (hp _))) (abs_nonneg _) (abs_nonneg _)).trans ?_
      exact (mul_le_mul_of_nonneg_right (cv_iter_bound hd hE _ _) (by positivity : 0 ≤ B+B)).trans
        (le_of_eq (by ring))
    · rw [Finset.sum_eq_zero (fun i hi => by rw [hz i (by rintro rfl; contradiction),zero_mul]),abs_zero]
      positivity
  · have he (i : ℤ) : (l.map (fun a => slope a i)).prod = 1 := by
      apply List.prod_eq_one
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      cases x with
      | none => rfl
      | some j => exact False.elim (h ⟨j,hx⟩)
    simp only [coeff,he,neg_mul,one_mul,Finset.sum_neg_distrib,abs_neg]
    exact time_weight_le hd hb hv hE hT hp _ _

end Bost.An.Cn.Var

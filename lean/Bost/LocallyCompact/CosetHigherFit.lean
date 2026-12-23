module

public import Bost.LocallyCompact.CosetEntropySmooth
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {J : Type*} [Fintype J]

theorem norm_one_le_of_entropic_response {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (q v rhs : J → ℝ) (hq : ∀ i, 0 < q i) (hqs : ∑ i, q i = 1)
    {H : ℝ} (hH : 0 ≤ H) (hRhs : ∀ i, |rhs i| ≤ R)
    (he : H + (∑ i, (v i)^2 / q i)/Λ = ∑ i, v i*rhs i) :
    (∑ i, |v i|) ≤ Λ*R := by
  let L := ∑ i, |v i|
  let F := ∑ i, (v i)^2/q i
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le
  have hC : L ≤ Real.sqrt F := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset J)
      (fun i => |v i|/(Real.sqrt (q i))) (fun i => Real.sqrt (q i))
    have ha (i : J) : |v i|/Real.sqrt (q i)*Real.sqrt (q i) = |v i| :=
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hq i))
    have hb (i : J) : (|v i|/Real.sqrt (q i))^2 = (v i)^2/q i := by
      rw [div_pow, sq_abs, Real.sq_sqrt (hq i).le]
    simp only [ha,hb,Real.sq_sqrt (hq _).le,hqs,Real.sqrt_one,mul_one] at h
    exact h
  have hsq : L^2 ≤ F := by
    have h := (sq_le_sq.mpr (by rwa [abs_of_nonneg hL,abs_of_nonneg (Real.sqrt_nonneg _)] : |L| ≤ |Real.sqrt F|))
    simpa only [Real.sq_sqrt hF] using h
  have hlin : (∑ i, v i*rhs i) ≤ L*R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRhs i) (abs_nonneg _))
  have hB : F ≤ (Λ*R)*L := by
    have hb : F/Λ ≤ L*R := by linarith only [he,hH,hlin]
    calc
      F ≤ (L*R)*Λ := (div_le_iff₀ hΛ).mp hb
      _ = (Λ*R)*L := by ring
  rcases hL.eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg hΛ.le hR)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq.trans hB) hp

theorem relative_le_of_entropic_response {Λ R B : ℝ} (hΛ : 0 < Λ)
    (q v rhs hs : J → ℝ) (hq : ∀ i, 0 < q i) (hqs : ∑ i, q i = 1)
    (hv : ∑ i, v i = 0) (hRhs : ∀ i, |rhs i| ≤ R) (hScore : ∀ i, |hs i| ≤ B)
    (c : ℝ) (he : ∀ i, hs i + (v i / q i)/Λ = c + rhs i) (i : J) :
    |v i/q i| ≤ 2*Λ*(R+B) := by
  have h₁ : (∑ j, q j*hs j) = c+(∑ j, q j*rhs j) := by
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset J)) rfl
      (fun j _ => congrArg (q j * ·) (he j))
    have hcancel (j : J) : q j*((v j/q j)/Λ) = v j/Λ := by
      field_simp [(hq j).ne',hΛ.ne']
    simp only [mul_add,hcancel,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
      hv,hqs,zero_div,add_zero,one_mul] at hh
    exact hh
  have boundedMean (f : J → ℝ) {K : ℝ} (hf : ∀ j, |f j| ≤ K) :
      |∑ j, q j*f j| ≤ K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ = ∑ j, q j*|f j| := by simp [abs_mul,abs_of_nonneg (hq _).le]
      _ ≤ ∑ j, q j*K := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (hq j).le
      _ = K := by rw [← Finset.sum_mul,hqs,one_mul]
  have hc : |c| ≤ B+R := by
    rw [show c = (∑ j, q j*hs j)-(∑ j, q j*rhs j) by linarith only [h₁]]
    exact (abs_sub _ _).trans (add_le_add (boundedMean hs hScore) (boundedMean rhs hRhs))
  have hdiv : (v i/q i)/Λ = c+rhs i-hs i := by linarith only [he i]
  have h := (abs_sub (c+rhs i) (hs i)).trans (add_le_add
    ((abs_add_le c (rhs i)).trans (add_le_add hc (hRhs i))) (hScore i))
  rw [← hdiv, abs_div, abs_of_pos hΛ] at h
  exact ((div_le_iff₀ hΛ).mp h).trans_eq (by ring)

end Bost.LocallyCompact

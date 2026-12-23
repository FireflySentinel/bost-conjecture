module

public import Bost.Analytic.CStarSqrtCommutator

@[expose] public section

noncomputable section
open scoped Polynomial CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

omit [PartialOrder D] [StarOrderedRing D] in
private theorem norm_pow_sub_pow_le (a b : D) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n * ‖a-b‖ := by
  nontriviality D
  induction n with
  | zero => simp
  | succ n ih =>
    have hAn : ‖a^n‖ ≤ 1 := (norm_pow_le a n).trans (pow_le_one₀ (norm_nonneg a) ha)
    rw [pow_succ,pow_succ,show a^n*a-b^n*b=a^n*(a-b)+(a^n-b^n)*b by noncomm_ring]
    calc
      _ ≤ ‖a^n*(a-b)‖+‖(a^n-b^n)*b‖ := norm_add_le _ _
      _ ≤ ‖a-b‖+n*‖a-b‖ := add_le_add
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans_eq (one_mul _)))
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ((mul_one _).trans_le ih)))
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,add_comm]

omit [PartialOrder D] [StarOrderedRing D] in
private theorem exists_polynomialLipschitz (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : D, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖Polynomial.aeval a p-Polynomial.aeval b p‖ ≤ K*‖a-b‖ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP,h₁⟩ := hp
    obtain ⟨Q,hQ,h₂⟩ := hq
    refine ⟨P+Q,add_nonneg hP hQ,fun a b ha hb => ?_⟩
    rw [map_add,map_add,show Polynomial.aeval a p+Polynomial.aeval a q-
        (Polynomial.aeval b p+Polynomial.aeval b q) =
      (Polynomial.aeval a p-Polynomial.aeval b p)+(Polynomial.aeval a q-Polynomial.aeval b q) by abel,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ a b ha hb) (h₂ a b ha hb))
  | monomial n r =>
    refine ⟨‖r‖*n,mul_nonneg (norm_nonneg _) (Nat.cast_nonneg n),fun a b ha hb => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,Polynomial.aeval_C,
      Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_X,← Algebra.smul_def,← Algebra.smul_def,← smul_sub,
      norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le a b ha hb n) (norm_nonneg r)

theorem exists_sqrt_sub_sqrt_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : D, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ‖a-b‖ < δ →
      ‖CFC.sqrt a-CFC.sqrt b‖ < ε := by
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (0 : ℝ) 1 Real.sqrt
    Real.continuous_sqrt.continuousOn η hη
  obtain ⟨K,hK,hL⟩ := exists_polynomialLipschitz (D := D) p
  let δ := ε/(4*(K+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun a b ha ha₁ hb hb₁ hab => ?_⟩
  have hPoly (x : D) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
      ‖CFC.sqrt x-Polynomial.aeval x p‖ ≤ η := by
    have hx' : IsSelfAdjoint x := IsSelfAdjoint.of_nonneg hx
    rw [CFC.sqrt_eq_real_sqrt x hx,cfcₙ_eq_cfc (hf0 := by simp),← cfc_polynomial p x hx',← cfc_sub ..]
    refine norm_cfc_le hη.le fun y hy => ?_
    have hy' := (CFC.le_one_iff (R := ℝ) x hx').mp hx₁ y hy
    have hr := hp y ⟨spectrum_nonneg_of_nonneg hx hy,hy'⟩
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact hr.le
  have hNorm (x : D) (hx : 0 ≤ x) (hx₁ : x ≤ 1) : ‖x‖ ≤ 1 := by
    exact (CStarAlgebra.norm_le_iff_le_algebraMap x zero_le_one hx).mpr (by simpa only [map_one] using hx₁)
  have hLip := hL a b (hNorm a ha ha₁) (hNorm b hb hb₁)
  have hError : K*‖a-b‖ ≤ η := by
    have he : (K+1)*δ=η := by unfold δ η; field_simp
    exact ((mul_le_mul_of_nonneg_left hab.le hK).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le)).trans_eq he
  have hB : ‖Polynomial.aeval b p-CFC.sqrt b‖ ≤ η := by rw [norm_sub_rev]; exact hPoly b hb hb₁
  have hTotal : η+η+η < ε := by unfold η; linarith
  rw [show CFC.sqrt a-CFC.sqrt b =
    (CFC.sqrt a-Polynomial.aeval a p)+(Polynomial.aeval a p-Polynomial.aeval b p)+
      (Polynomial.aeval b p-CFC.sqrt b) by abel]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hPoly a ha ha₁) (hLip.trans hError))) hB)).trans_lt hTotal

end Bost.Analytic

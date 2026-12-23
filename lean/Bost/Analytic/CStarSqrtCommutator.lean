module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped Polynomial CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D]

private theorem norm_pow_commutator_le (a b : D) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖a^n*b-b*a^n‖ ≤ n * ‖a*b-b*a‖ := by
  nontriviality D
  induction n with
  | zero => simp
  | succ n ih =>
      have h₁ : ‖a ^ n‖ ≤ 1 := (norm_pow_le a n).trans (pow_le_one₀ (norm_nonneg a) ha)
      rw [pow_succ, show (a^n*a)*b-b*(a^n*a) = (a^n)*(a*b-b*a)+(a^n*b-b*a^n)*a by noncomm_ring]
      calc
        _ ≤ ‖a^n*(a*b-b*a)‖ + ‖(a^n*b-b*a^n)*a‖ := norm_add_le _ _
        _ ≤ ‖a*b-b*a‖ + n*‖a*b-b*a‖ := by
          apply add_le_add
          · exact (norm_mul_le _ _).trans
              ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (one_mul _))
          · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
              ((mul_one _).trans_le ih))
        _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,add_comm]

private theorem exists_norm_polynomial_commutator_le (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : D), ‖a‖ ≤ 1 →
      ‖Polynomial.aeval a p*b-b*Polynomial.aeval a p‖ ≤ K * ‖a*b-b*a‖ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨C,hC,hp⟩ := hp
      obtain ⟨K,hK,hq⟩ := hq
      refine ⟨C+K, add_nonneg hC hK, fun a b ha => ?_⟩
      rw [map_add,show ((Polynomial.aeval a p + Polynomial.aeval a q)*b -
        b*(Polynomial.aeval a p + Polynomial.aeval a q)) =
          ((Polynomial.aeval a p)*b-b*Polynomial.aeval a p) +
          ((Polynomial.aeval a q)*b-b*Polynomial.aeval a q) by noncomm_ring, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hp a b ha) (hq a b ha))
  | monomial n r =>
      refine ⟨‖r‖*n, mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _), fun a b ha => ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_pow_commutator_le a b ha n) (norm_nonneg _)

variable [PartialOrder D] [StarOrderedRing D]

theorem exists_small_sqrt_commutator (b : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : D, 0 ≤ a → a ≤ 1 → ‖a*b-b*a‖ < δ →
      ‖CFC.sqrt a*b-b*CFC.sqrt a‖ < ε := by
  let η := ε/(4*(‖b‖+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (0 : ℝ) 1 Real.sqrt
    Real.continuous_sqrt.continuousOn η hη
  obtain ⟨K,hK,hP⟩ := exists_norm_polynomial_commutator_le (D := D) p
  let δ := ε/(4*(K+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun a ha₀ ha₁ ha => ?_⟩
  let v := Polynomial.aeval a p
  let s := CFC.sqrt a
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha₀
  have hv : ‖s-v‖ ≤ η := by
    change ‖CFC.sqrt a-Polynomial.aeval a p‖ ≤ η
    rw [CFC.sqrt_eq_real_sqrt a ha₀, cfcₙ_eq_cfc (hf0 := by simp),
      ← cfc_polynomial p a hsa, ← cfc_sub ..]
    refine norm_cfc_le hη.le fun r hr => ?_
    have hr₁ := (CFC.le_one_iff (R := ℝ) a hsa).mp ha₁ r hr
    have hb := hp r ⟨spectrum_nonneg_of_nonneg ha₀ hr,hr₁⟩
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hb.le
  have h₁Norm : ‖(1 : D)‖ ≤ 1 := by
    by_contra! h
    have hm : ‖(1 : D)‖ = ‖(1 : D)‖ * ‖(1 : D)‖ := by
      simpa only [star_one, mul_one] using (CStarRing.norm_self_mul_star (x := (1 : D)))
    nlinarith [mul_pos (by linarith : 0 < ‖(1 : D)‖) (sub_pos.mpr h)]
  have haNorm : ‖a‖ ≤ 1 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg ha₁ ha₀).trans h₁Norm
  have hSmall : ‖v*b-b*v‖ ≤ K*‖a*b-b*a‖ := hP a b haNorm
  have h₁ : ‖(s-v)*b‖ ≤ η*‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have h₂ : ‖b*(s-v)‖ ≤ η*‖b‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _))
  have he : s*b-b*s = (s-v)*b+(v*b-b*v)-b*(s-v) := by noncomm_ring
  have h₃ : (‖b‖ + 1)*η = ε/4 := by unfold η; field_simp
  have h₄ : (K + 1)*δ = ε/4 := by unfold δ; field_simp
  have hKδ : K*‖a*b-b*a‖ ≤ ε/4 :=
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg
      (a*b-b*a))).trans (mul_le_mul_of_nonneg_left ha.le (by positivity))).trans_eq h₄
  have hηb : η*‖b‖ ≤ ε/4 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq h₃
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

end Bost.Analytic

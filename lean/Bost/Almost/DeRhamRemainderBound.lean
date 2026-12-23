module

public import Bost.Almost.DeRhamAmbientPolynomial

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem differentialRemainder_norm_bound {R : Type*} [NormedRing R] (S B : ℕ → R)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 1 ≤ K) (h₁ : ‖(1:R)‖ ≤ 1)
    (hS : ∀ j, ‖S j‖ ≤ K) (n : ℕ) (hB : ∀ j < n, ‖B j‖ ≤ M) :
    ‖differentialRemainder S B n‖ ≤ n*M*K^n := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hc (m : ℕ) : ‖differentialChange S m‖ ≤ K^m := by
    induction m with
    | zero => simpa only [differentialChange,pow_zero] using h₁
    | succ m ih =>
      rw [differentialChange,pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hS m) ih (norm_nonneg _) hK0)
  induction n with
  | zero => simp [differentialRemainder]
  | succ n ih =>
    replace ih := ih fun j hj => hB j (Nat.lt_succ_of_lt hj)
    rw [differentialRemainder]
    calc
      _ ≤ ‖S n*differentialRemainder S B n‖+‖B n*differentialChange S n‖ := norm_add_le _ _
      _ ≤ K*((n:ℝ)*M*K^n)+M*K^n :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hS n) ih (norm_nonneg _) hK0))
          ((norm_mul_le _ _).trans (mul_le_mul (hB n (Nat.lt_succ_self n)) (hc n) (norm_nonneg _) hM))
      _ ≤ K*((n:ℝ)*M*K^n)+M*K^(n+1) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM)
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hK0 n) hK
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

theorem differentialRemainder_opNorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S B : ℕ → E →L[ℂ] E) {M K : ℝ} (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hS : ∀ j, ‖S j‖ ≤ K) (n : ℕ) (hB : ∀ j < n, ‖B j‖ ≤ M) :
    ‖differentialRemainder S B n‖ ≤ n*M*K^n :=
  differentialRemainder_norm_bound S B hM hK ContinuousLinearMap.norm_id_le hS n hB

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem exists_correctionRemainderPolynomial_bound (H A : ℝ) (hA : 0 ≤ A) (n : ℕ) (hn : n ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞), |t| ≤ H → |a| ≤ A →
      ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1 →
      ‖(C.correctionRemainderPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n n).op t p hp‖ ≤ M := by
  obtain ⟨K,E,hK,hE,hbound⟩ := C.uniformLocalRawOpBounds H
  let W := C.rhoWedgeBound
  let DN := A/(n:ℝ)
  let M₀ := DN*W*(E+A*2*W*K)
  have hW := C.rhoWedgeBound_nonneg
  have hD : 0 ≤ DN := by dsimp [DN]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  refine ⟨n*M₀*2^n,by positivity,?_⟩
  intro t a p hpF hp ht ha hsmall
  rw [C.correctedTPolynomial_remainder hp a n hsmall]
  have hS : ‖(C.deRhamCorrectionAmbientStep (t := t) hp (a/n) hsmall).val‖ ≤ 2 := by
    rw [deRhamCorrectionAmbientStep,differentialStepUnit_val]
    refine (norm_add_le _ _).trans
      ((add_le_add (b := (1:ℝ)) ?_ hsmall.le).trans_eq one_add_one_eq_two)
    exact ContinuousLinearMap.norm_id_le
  have hb : ∀ j < n, ‖C.correctionStepAmbientB (t := t) hp a n j‖ ≤ M₀ := by
    intro j hj
    obtain ⟨hk,he⟩ := hbound t p hpF hp ht
    have hw := C.rhoWedgeOp_norm (t := t) (p := p)
    have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hd : |a/(n:ℝ)| ≤ DN := by
      rw [abs_div,abs_of_pos hnR]
      exact div_le_div_of_nonneg_right ha hnR.le
    have hj' : |(j:ℝ)*(a/n)| ≤ A := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j),abs_div,abs_of_pos hnR]
      calc
        _ ≤ (n:ℝ)*(A/n) := mul_le_mul (by exact_mod_cast hj.le)
          (div_le_div_of_nonneg_right ha hnR.le) (by positivity) (by positivity)
        _ = A := by field_simp
    rw [correctionStepAmbientB]
    apply (norm_mul_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul (mul_le_mul hd hw (norm_nonneg _) hD) ?_ (norm_nonneg _) (by positivity)
    rw [correctionStepAmbientM]
    refine (norm_sub_le _ _).trans (add_le_add he ?_)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := (norm_mul_le (C.rhoWedgeOp t p) (C.KOp (s := t) hp)).trans
      (mul_le_mul hw hk (norm_nonneg _) hW)
    have h₂ := (norm_mul_le (C.KOp (s := t) hp) (C.rhoWedgeOp t p)).trans
      (mul_le_mul hk hw (norm_nonneg _) hK)
    have he' := mul_le_mul hj' ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _) hA
    exact he'.trans_eq (by ring)
  generalize (C.deRhamCorrectionAmbientStep (t := t) hp (a/n) hsmall).val = S at hS ⊢
  generalize C.correctionStepAmbientB (t := t) hp a n = B at hb ⊢
  exact differentialRemainder_opNorm_bound (fun _ => S) B hM₀ one_le_two (fun _ => hS) n hb

end Chart

end Bost.Lafforgue

module

public import Bost.LocallyCompact.SoftMaximumHessian
public import Bost.LocallyCompact.FitDerivativeRemainder
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
open Set Function
open scoped ContDiff

namespace Bost.LocallyCompact

variable {I : Type*} [Fintype I] [Nonempty I]

private def signedEvaluation (i : I × Bool) : (I → ℝ) →L[ℝ] ℝ :=
  if i.2 then ContinuousLinearMap.proj i.1 else -ContinuousLinearMap.proj i.1

omit [Fintype I] [Nonempty I] in
@[simp] private theorem signedEvaluation_apply (i : I × Bool) (w : I → ℝ) :
    signedEvaluation i w = signedCoordinate w i := by rcases i with ⟨i,b⟩; cases b <;> simp [signedEvaluation,signedCoordinate]

omit [Nonempty I] in
private theorem signedEvaluation_norm_le (i : I × Bool) : ‖signedEvaluation i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [signedEvaluation_apply,one_mul]
  rcases i with ⟨i,b⟩
  cases b <;> simpa [signedCoordinate] using norm_le_pi_norm w i

omit [Nonempty I] in
private theorem norm_exp_signed_iteratedFDeriv_le (Λ : ℝ) (i : I × Bool) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun w => Real.exp (Λ*signedCoordinate w i)) 0‖ ≤ |Λ|^m := by
  let L := signedEvaluation i
  let expΛ := fun t : ℝ => Real.exp (Λ*t)
  simp_rw [← signedEvaluation_apply]
  change ‖iteratedFDeriv ℝ m (expΛ ∘ L) 0‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (f := expΛ) (by unfold expΛ; fun_prop) 0 le_rfl,map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,expΛ,iteratedDeriv_exp_const_mul,mul_zero,Real.exp_zero,
    mul_one,Real.norm_eq_abs,abs_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (signedEvaluation_norm_le i))

private def weightedExponential (Λ : ℝ) (P : I × Bool → ℝ) (w : I → ℝ) : ℝ :=
  ∑ i, P i*Real.exp (Λ*signedCoordinate w i)

omit [Nonempty I] in
private theorem contDiff_weightedExponential (Λ : ℝ) (P : I × Bool → ℝ) :
    ContDiff ℝ ∞ (weightedExponential Λ P) := by
  unfold weightedExponential
  apply ContDiff.sum
  intro i _
  simp only [← signedEvaluation_apply]
  exact contDiff_const.mul ((contDiff_const.mul (signedEvaluation i).contDiff).exp)

omit [Nonempty I] in
private theorem norm_weightedExponential_iteratedFDeriv_le (Λ : ℝ) (P : I × Bool → ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (weightedExponential Λ P) 0‖ ≤ (∑ i, |P i|)*|Λ|^m := by
  let f := fun (i : I × Bool) (w : I → ℝ) => Real.exp (Λ*signedCoordinate w i)
  have hf (i : I × Bool) : ContDiff ℝ (m:ℕ∞ω) (f i) := by
    simp only [f,← signedEvaluation_apply]
    exact (contDiff_const.mul (signedEvaluation i).contDiff).exp
  change ‖iteratedFDeriv ℝ m (fun w => ∑ i, P i*f i w) 0‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (contDiff_const.mul (hf i)).contDiffAt),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : iteratedFDeriv ℝ m (fun w => P i * f i w) 0 = P i • iteratedFDeriv ℝ m (f i) 0 := by
    exact iteratedFDeriv_const_smul_apply' (a := P i) (hf i).contDiffAt
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_exp_signed_iteratedFDeriv_le Λ i m) (abs_nonneg _)

private theorem gradient_translated (Λ : ℝ) (w a z : I → ℝ) :
    softMaximumGradient Λ (w+z) a =
      weightedExponential Λ (fun i => softWeights Λ w i*signedCoordinate a i) z /
        weightedExponential Λ (softWeights Λ w) z := by
  let d := ∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i))
  let e := ∑ i, (Real.exp (Λ*(w+z) i)+Real.exp (-Λ*(w+z) i))
  have hd : 0 < d := softMaximum_sum_pos Λ w
  have ht (i : I × Bool) : softWeights Λ w i * Real.exp (Λ*signedCoordinate z i) =
      Real.exp (Λ*signedCoordinate (w+z) i)/d := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [softWeights,signedCoordinate,d,div_mul_eq_mul_div,← Real.exp_add,mul_add,neg_add_rev,add_comm,neg_mul]
  have hz (i : I × Bool) : softWeights Λ (w+z) i = Real.exp (Λ*signedCoordinate (w+z) i)/e := by
    rcases i with ⟨i,b⟩; cases b <;> simp only [softWeights,signedCoordinate,e,neg_mul,mul_neg,Bool.false_eq_true,ite_false,ite_true]
  have hsum : (∑ i : I × Bool, Real.exp (Λ*signedCoordinate (w+z) i)) = e := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,signedCoordinate,e,Bool.false_eq_true,ite_false,ite_true,mul_neg,neg_mul]
  have hN : weightedExponential Λ (fun i => softWeights Λ w i*signedCoordinate a i) z =
      (∑ i, Real.exp (Λ*signedCoordinate (w+z) i)*signedCoordinate a i)/d := by
    rw [weightedExponential,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_right_comm,ht,div_mul_eq_mul_div])
  have hD : weightedExponential Λ (softWeights Λ w) z = e/d := by
    simp_rw [weightedExponential,ht,← Finset.sum_div,hsum]
  rw [softMaximumGradient_signed,hN,hD]
  rw [div_div_div_cancel_right₀ hd.ne']
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by rw [hz,div_mul_eq_mul_div])

theorem exists_softMaximumGradient_iteratedFDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I] (Λ : ℝ) (w a : I → ℝ),
      ‖iteratedFDeriv ℝ m (fun z => softMaximumGradient Λ z a) w‖ ≤ C*‖a‖*|Λ|^m := by
  let b (i : ℕ) := ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) 1‖
  let C := 1+∑ i ∈ Finset.range (m+1), b i
  have hC : 0 ≤ C := by unfold C b; positivity
  have hC' (i : ℕ) (hi : i ≤ m) : b i ≤ C :=
    (Finset.single_le_sum (f := b) (s := Finset.range (m+1)) (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨(2:ℝ)^m*(m.factorial:ℝ)*C,by positivity,fun {I} _ _ Λ w a => ?_⟩
  let P := softWeights Λ w
  let N := weightedExponential Λ (fun i => P i*signedCoordinate a i)
  let D := weightedExponential Λ P
  have hN : ContDiff ℝ ∞ N := contDiff_weightedExponential ..
  have hD : ContDiff ℝ ∞ D := contDiff_weightedExponential ..
  have hpos (z : I → ℝ) : 0 < D z := by
    refine Finset.sum_pos (fun i _ => mul_pos ?_ (Real.exp_pos _)) Finset.univ_nonempty
    exact div_pos (Real.exp_pos _) (softMaximum_sum_pos Λ w)
  have hD₀ : D 0 = 1 := by
    simp only [D,weightedExponential,← signedEvaluation_apply,map_zero,mul_zero,Real.exp_zero,mul_one]
    exact softWeights_sum Λ w
  have hp := softWeights_nonneg Λ w
  have hd (i : ℕ) : ‖iteratedFDeriv ℝ i D 0‖ ≤ |Λ|^i := by
    simpa only [P,abs_of_nonneg (hp _),softWeights_sum,one_mul] using
      norm_weightedExponential_iteratedFDeriv_le Λ P i
  have hn (i : ℕ) : ‖iteratedFDeriv ℝ i N 0‖ ≤ ‖a‖*|Λ|^i := by
    refine (norm_weightedExponential_iteratedFDeriv_le Λ _ i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [P,abs_mul,abs_of_nonneg (hp _)]
    calc
      _ ≤ ∑ t, softWeights Λ w t*‖a‖ := Finset.sum_le_sum fun t _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hp t)
        rcases t with ⟨j,s⟩
        cases s <;> simpa [signedCoordinate,← Real.norm_eq_abs] using norm_le_pi_norm a j
      _ = _ := by rw [← Finset.sum_mul,softWeights_sum,one_mul]
  have hinv (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (fun z => (D z)⁻¹) 0‖ ≤ (i.factorial:ℝ)*C*|Λ|^i := by
    refine norm_iteratedFDeriv_comp_le' (t := ({0} : Set ℝ)ᶜ) (range_subset_iff.mpr fun z => (hpos z).ne')
      (isClosed_singleton.isOpen_compl.uniqueDiffOn) (contDiffOn_inv ℝ) hD (by simp) 0 ?_ (fun j _ _ => hd j)
    intro j hj
    rw [hD₀,iteratedFDerivWithin_of_isOpen _ isClosed_singleton.isOpen_compl (by norm_num)]
    exact hC' j (hj.trans hi)
  have hshift : (fun z => softMaximumGradient Λ (w+z) a) = fun z => N z*(D z)⁻¹ := by
    ext z
    rw [gradient_translated,div_eq_mul_inv]
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => softMaximumGradient Λ z a) m w 0
  rw [add_zero,hshift] at he
  rw [← he]
  refine (norm_iteratedFDeriv_mul_le hN (hD.inv fun z => (hpos z).ne') 0 (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*(‖a‖*|Λ|^i)*
        (((m-i).factorial:ℝ)*C*|Λ|^(m-i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hn i) (by positivity)) (hinv _ (Nat.sub_le _ _))
        (norm_nonneg _) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*((m.factorial:ℝ)*C*‖a‖*|Λ|^m) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he : |Λ|^i*|Λ|^(m-i) = |Λ|^m := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      have hf : ((m-i).factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
      rw [show (m.choose i:ℝ)*(‖a‖*|Λ|^i)*(((m-i).factorial:ℝ)*C*|Λ|^(m-i)) =
        (m.choose i:ℝ)*(((m-i).factorial:ℝ)*C*‖a‖*(|Λ|^i*|Λ|^(m-i))) by ring,he]
      gcongr
    _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]; ring

end Bost.LocallyCompact

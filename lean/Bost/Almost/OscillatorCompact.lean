module

public import Bost.Almost.OscillatorTransform
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set

namespace Bost.Amenable

variable {m : ℕ}

abbrev OscillatorSpace (m : ℕ) := lp (fun n : Fin m → ℕ => ExcitationBlock n) 2

@[simp] theorem oscillatorTransform_apply (x : OscillatorSpace m) (n : Fin m → ℕ) :
    oscillatorTransform x n = oscillatorBlockTransform n (x n) := rfl

theorem oscillatorBlockTransform_selfAdjoint (n : Fin m → ℕ) (x y : ExcitationBlock n) :
    ⟪oscillatorBlockTransform n x,y⟫_ℂ = ⟪x,oscillatorBlockTransform n y⟫_ℂ := by
  change ⟪((Real.sqrt (1+excitationEnergy n):ℝ):ℂ)⁻¹ • excitationOperator n x.val,y.val⟫_ℂ =
    ⟪x.val,((Real.sqrt (1+excitationEnergy n):ℝ):ℂ)⁻¹ • excitationOperator n y.val⟫_ℂ
  rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,excitationOperator_selfAdjoint]

theorem oscillatorTransform_selfAdjoint (x y : OscillatorSpace m) :
    ⟪oscillatorTransform x,y⟫_ℂ = ⟪x,oscillatorTransform y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun n => oscillatorBlockTransform_selfAdjoint n _ _

def oscillatorDefect : OscillatorSpace m →L[ℂ] OscillatorSpace m :=
  1-oscillatorTransform*oscillatorTransform

theorem oscillatorDefect_apply (x : OscillatorSpace m) (n : Fin m → ℕ) :
    oscillatorDefect x n = (((1+excitationEnergy n)⁻¹:ℝ):ℂ) • x n := by
  change x n-oscillatorBlockTransform n (oscillatorBlockTransform n (x n)) = _
  rw [oscillatorBlockTransform_square]
  have h : 0 < 1+excitationEnergy n := by linarith [excitationEnergy_nonneg n]
  have h' : (1:ℂ)-((excitationEnergy n/(1+excitationEnergy n):ℝ):ℂ) = (((1+excitationEnergy n)⁻¹:ℝ):ℂ) := by
    have hr : 1-excitationEnergy n/(1+excitationEnergy n) = (1+excitationEnergy n)⁻¹ := by field_simp; ring
    exact_mod_cast hr
  rw [← h',sub_smul,one_smul]

def oscillatorTruncation (S : Finset (Fin m → ℕ)) : OscillatorSpace m →L[ℂ] OscillatorSpace m :=
  ∑ n ∈ S, (((1+excitationEnergy n)⁻¹:ℝ):ℂ) •
    (lp.singleContinuousLinearMap ℂ (fun n : Fin m → ℕ => ExcitationBlock n) 2 n).comp
      (lp.evalCLM ℂ (fun n : Fin m → ℕ => ExcitationBlock n) 2 n)

theorem oscillatorTruncation_compact (S : Finset (Fin m → ℕ)) : IsCompactOperator (oscillatorTruncation S) := by
  change oscillatorTruncation S ∈ compactOperator (RingHom.id ℂ) (OscillatorSpace m) (OscillatorSpace m)
  apply Submodule.sum_mem
  intro n hn
  apply Submodule.smul_mem
  have : FiniteDimensional ℂ (ExcitationBlock n) := inferInstance
  have : ProperSpace (ExcitationBlock n) := FiniteDimensional.proper ℂ _
  exact (isCompactOperator_of_locallyCompactSpace_dom (lp.evalCLM ℂ (fun n : Fin m → ℕ => ExcitationBlock n) 2 n)).clm_comp
    (lp.singleContinuousLinearMap ℂ (fun n : Fin m → ℕ => ExcitationBlock n) 2 n)

theorem oscillatorTruncation_apply (S : Finset (Fin m → ℕ)) (x : OscillatorSpace m) (n : Fin m → ℕ) :
    oscillatorTruncation S x n = if n ∈ S then (((1+excitationEnergy n)⁻¹:ℝ):ℂ) • x n else 0 := by
  classical
  simp only [oscillatorTruncation,sum_apply,lp.coeFn_sum,Finset.sum_apply,smul_apply,comp_apply,lp.singleContinuousLinearMap_apply,lp.coeFn_smul,Pi.smul_apply]
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn,Finset.sum_eq_single n]
    · rw [lp.single_apply_self]
      rfl
    · intro j hj hnen
      rw [lp.single_apply_ne _ _ _ (Ne.symm hnen),smul_zero]
    · exact fun h => False.elim (h hn)
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    rw [lp.single_apply_ne _ _ _ (fun h : n = j => hn (h.symm ▸ hj)),smul_zero]

theorem oscillatorEnergy_finite (A : ℝ) : {n : Fin m → ℕ | excitationEnergy n ≤ A}.Finite := by
  let k : ℕ := ⌈max 0 A⌉₊
  have hfin : (Set.univ : Set (Fin m → Fin (k+1))).Finite := finite_univ
  refine (hfin.image (fun v j => (v j).val)).subset ?_
  intro n hn
  have H (j : Fin m) : n j ≤ k := by
    have h : (n j:ℝ) ≤ ∑ l : Fin m, (n l:ℝ) := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    have hA : 2*∑ l : Fin m, (n l:ℝ) ≤ A := hn
    have hk : A ≤ (k:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have hn' : (n j:ℝ) ≤ (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n j)]
    exact_mod_cast hn'
  exact ⟨fun j => ⟨n j,Nat.lt_succ_of_le (H j)⟩,mem_univ _,rfl⟩

theorem oscillatorDefect_compact : IsCompactOperator (oscillatorDefect (m := m)) := by
  classical
  apply isClosed_setOfPred_isCompactOperator.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let S := (oscillatorEnergy_finite (m := m) (2/ε)).toFinset
  have hS (n : Fin m → ℕ) : n ∉ S → ε/2 ≥ (1+excitationEnergy n)⁻¹ := by
    intro hn
    have hgt : 2/ε < excitationEnergy n := by
      apply lt_of_not_ge
      intro h
      exact hn ((Set.Finite.mem_toFinset _).2 h)
    change (1+excitationEnergy n)⁻¹ ≤ ε/2
    rw [inv_le_comm₀ (by linarith [excitationEnergy_nonneg n]) (half_pos hε)]
    have h' : (ε/2)⁻¹ = 2/ε := by field_simp
    rw [h']
    linarith
  refine ⟨oscillatorTruncation S,oscillatorTruncation_compact S,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) (half_lt_self hε)
  have hpt (n : Fin m → ℕ) : ‖((oscillatorDefect (m := m)-oscillatorTruncation S) x) n‖ ≤ ε/2 * ‖x n‖ := by
    change ‖oscillatorDefect x n-oscillatorTruncation S x n‖ ≤ _
    rw [oscillatorDefect_apply,oscillatorTruncation_apply]
    split_ifs with hn
    · rw [sub_self,norm_zero]; positivity
    · rw [sub_zero,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith [excitationEnergy_nonneg n]))]
      exact mul_le_mul_of_nonneg_right (hS n hn) (norm_nonneg _)
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun t => ?_
  have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
  simp only [h2,Real.rpow_two]
  calc
    ∑ n ∈ t, ‖((oscillatorDefect (m := m)-oscillatorTruncation S) x) n‖^2 ≤ ∑ n ∈ t, (ε/2*‖x n‖)^2 :=
      Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2
    _ = (ε/2)^2 * (∑ n ∈ t, ‖x n‖^2) := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ (ε/2*‖x‖)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [h2,Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x t

end Bost.Amenable

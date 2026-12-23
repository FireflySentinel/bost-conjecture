module

public import Bost.Almost.OscillatorBlock
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.Amenable

variable {m : ℕ}

abbrev ExcitationBlock (n : Fin m → ℕ) := excitationSubspace n

def oscillatorBlockOperator (n : Fin m → ℕ) : ExcitationBlock n →L[ℂ] ExcitationBlock n :=
  ((excitationOperator n).restrict (excitationOperator_preserves n)).toContinuousLinearMap

@[simp] theorem oscillatorBlockOperator_val (n : Fin m → ℕ) (x : ExcitationBlock n) :
    (oscillatorBlockOperator n x).val = excitationOperator n x.val := rfl

theorem oscillatorBlockOperator_selfAdjoint (n : Fin m → ℕ) (x y : ExcitationBlock n) :
    ⟪oscillatorBlockOperator n x,y⟫_ℂ = ⟪x,oscillatorBlockOperator n y⟫_ℂ := excitationOperator_selfAdjoint n x.val y.val

theorem oscillatorBlockOperator_square (n : Fin m → ℕ) (x : ExcitationBlock n) :
    oscillatorBlockOperator n (oscillatorBlockOperator n x) = ((excitationEnergy n : ℝ) : ℂ) • x :=
  Subtype.ext (congrArg (fun T : Module.End ℂ (Fock m) => T x.val) (excitationOperator_square n))

theorem oscillatorBlockOperator_norm_sq (n : Fin m → ℕ) (x : ExcitationBlock n) :
    ‖oscillatorBlockOperator n x‖^2 = excitationEnergy n * ‖x‖^2 := by
  change ‖excitationOperator n x.val‖^2 = excitationEnergy n * ‖x.val‖^2
  have h := excitationOperator_selfAdjoint n x.val (excitationOperator n x.val)
  have hs : excitationOperator n (excitationOperator n x.val) = ((excitationEnergy n : ℝ) : ℂ) • x.val :=
    congrArg (fun T : Module.End ℂ (Fock m) => T x.val) (excitationOperator_square n)
  rw [hs,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have hh : ((‖excitationOperator n x.val‖^2:ℝ):ℂ) = ((excitationEnergy n * ‖x.val‖^2:ℝ):ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective hh

def oscillatorBlockTransform (n : Fin m → ℕ) : ExcitationBlock n →L[ℂ] ExcitationBlock n :=
  ((Real.sqrt (1+excitationEnergy n) : ℝ) : ℂ)⁻¹ • oscillatorBlockOperator n

theorem oscillatorBlockTransform_norm (n : Fin m → ℕ) (x : ExcitationBlock n) :
    ‖oscillatorBlockTransform n x‖ ≤ ‖x‖ := by
  have hp : 0 < 1+excitationEnergy n := by linarith [excitationEnergy_nonneg n]
  change ‖((Real.sqrt (1+excitationEnergy n) : ℝ) : ℂ)⁻¹ • oscillatorBlockOperator n x‖ ≤ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le,oscillatorBlockOperator_norm_sq]
  rw [inv_mul_eq_div,div_le_iff₀ hp]
  nlinarith [sq_nonneg ‖x‖]

theorem oscillatorBlockTransform_square (n : Fin m → ℕ) (x : ExcitationBlock n) :
    oscillatorBlockTransform n (oscillatorBlockTransform n x) = ((excitationEnergy n / (1+excitationEnergy n) : ℝ) : ℂ) • x := by
  have h : 0 < 1+excitationEnergy n := by linarith [excitationEnergy_nonneg n]
  change ((Real.sqrt (1+excitationEnergy n) : ℝ) : ℂ)⁻¹ • oscillatorBlockOperator n (((Real.sqrt (1+excitationEnergy n) : ℝ) : ℂ)⁻¹ • oscillatorBlockOperator n x) = _
  rw [map_smul,oscillatorBlockOperator_square,smul_smul,smul_smul]
  congr 1
  have hr : (Real.sqrt (1+excitationEnergy n))⁻¹*(Real.sqrt (1+excitationEnergy n))⁻¹*excitationEnergy n = excitationEnergy n/(1+excitationEnergy n) := by
    rw [← pow_two,inv_pow,Real.sq_sqrt h.le]
    field_simp
  exact_mod_cast hr

def oscillatorTransform : lp (fun n : Fin m → ℕ => ExcitationBlock n) 2 →L[ℂ] lp (fun n : Fin m → ℕ => ExcitationBlock n) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => oscillatorBlockTransform n (x n),
        memℓp_gen' (C := ‖x‖^2) fun s => by
          have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
          simp only [h2,Real.rpow_two]
          have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
          simp only [h2,Real.rpow_two] at h
          exact (Finset.sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (oscillatorBlockTransform_norm n (x n)) 2)).trans h⟩
      map_add' x y := lp.ext (funext fun n => map_add (oscillatorBlockTransform n) (x n) (y n))
      map_smul' a x := lp.ext (funext fun n => map_smul (oscillatorBlockTransform n) a (x n)) }
    1 (fun x => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg x) fun s => ?_
      have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
      simp only [h2,Real.rpow_two,LinearMap.coe_mk,AddHom.coe_mk] at h ⊢
      exact (Finset.sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (oscillatorBlockTransform_norm n (x n)) 2)).trans h)

end Bost.Amenable

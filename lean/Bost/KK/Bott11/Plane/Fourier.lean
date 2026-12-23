module

public import Bost.KK.Bott11.Plane.Multiplication
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

abbrev H := EucL2 ℂ

def fourierEquiv : H ≃ₗᵢ[ℂ] H := Lp.fourierTransformₗᵢ Euc ℂ

def transfer (A : H →L[ℂ] H) : H →L[ℂ] H :=
  fourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

theorem transfer_repr (A : H →L[ℂ] H) (x : H) : fourierEquiv (transfer A x) = A (fourierEquiv x) := by simp [transfer]

theorem transfer_mul (A B : H →L[ℂ] H) : transfer (A*B) = transfer A*transfer B := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_add (A B : H →L[ℂ] H) : transfer (A+B) = transfer A+transfer B := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_one : transfer (1 : H →L[ℂ] H) = 1 := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_smul (a : ℂ) (A : H →L[ℂ] H) : transfer (a • A) = a • transfer A := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_zero : transfer (0 : H →L[ℂ] H) = 0 := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_star (A : H →L[ℂ] H) : transfer (star A) = star (transfer A) := by
  rw [star_eq_adjoint (transfer A),eq_adjoint_iff]
  intro x y
  calc
    ⟪transfer (star A) x,y⟫_ℂ = ⟪fourierEquiv (transfer (star A) x),fourierEquiv y⟫_ℂ := (fourierEquiv.inner_map_map _ _).symm
    _ = ⟪fourierEquiv x,fourierEquiv (transfer A y)⟫_ℂ := by rw [transfer_repr,transfer_repr,star_eq_adjoint,adjoint_inner_left]
    _ = _ := fourierEquiv.inner_map_map _ _

theorem transfer_norm (A : H →L[ℂ] H) : ‖transfer A‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← fourierEquiv.norm_map (transfer A x),transfer_repr]
  simpa using A.le_opNorm (fourierEquiv x)

def multiplier (f : Euc →ᵇ ℂ) : H →L[ℂ] H := transfer (mulOp f)

theorem multiplier_ae (f : Euc →ᵇ ℂ) (x : H) : ⇑(fourierEquiv (multiplier f x)) =ᵐ[volume] fun t => f t * fourierEquiv x t := by
  rw [multiplier,transfer_repr]
  exact mulOp_ae f _

theorem multiplier_mul (f g : Euc →ᵇ ℂ) : multiplier (f*g) = multiplier f * multiplier g := by simp [multiplier,mulOp_mul,transfer_mul]
theorem multiplier_add (f g : Euc →ᵇ ℂ) : multiplier (f+g) = multiplier f + multiplier g := by simp [multiplier,mulOp_add,transfer_add]
theorem multiplier_star (f : Euc →ᵇ ℂ) : multiplier (star f) = star (multiplier f) := by simp [multiplier,mulOp_star,transfer_star]
theorem multiplier_one : multiplier 1 = 1 := by simp [multiplier,mulOp_one,transfer_one]
theorem multiplier_smul (a : ℂ) (f : Euc →ᵇ ℂ) : multiplier (a • f) = a • multiplier f := by simp [multiplier,mulOp_smul,transfer_smul]
theorem multiplier_norm (f : Euc →ᵇ ℂ) : ‖multiplier f‖ ≤ ‖f‖ := (transfer_norm _).trans (mulOp_norm _)

def multiplierHom : (Euc →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := multiplier
  map_one' := multiplier_one
  map_mul' := multiplier_mul
  map_zero' := by rw [multiplier,show mulOp (0 : Euc →ᵇ ℂ) = 0 from map_zero mulOpCLM,transfer_zero]
  map_add' := multiplier_add
  map_star' := multiplier_star
  commutes' a := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,multiplier_smul,multiplier_one]

def boundedOf {𝕜 : Type*} [RCLike 𝕜] (f : Euc → 𝕜) (hf : Continuous f) (M : ℝ) (hM : ∀ x,‖f x‖ ≤ M) : Euc →ᵇ 𝕜 :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (2*M) fun x y => by
    change dist (f x) (f y) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM x,hM y])

theorem boundedOf_apply {𝕜 : Type*} [RCLike 𝕜] (f : Euc → 𝕜) (hf : Continuous f) (M : ℝ) (hM : ∀ x,‖f x‖ ≤ M) (x : Euc) : boundedOf f hf M hM x = f x := rfl

def freq (x : Euc) : Euc := (2*Real.pi) • x

def denom (a : ℝ) (x : Euc) : ℝ := a^2+‖freq x‖^2

theorem denom_pos {a : ℝ} (ha : 0 < a) (x : Euc) : 0 < denom a x := by unfold denom; positivity

theorem freq_apply (x : Euc) (j : Fin 2) : freq x j = (2*Real.pi)*x j := rfl

theorem freq_sum_sq (x : Euc) : ∑ j,(freq x j)^2 = ‖freq x‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm

def qVal (a : ℝ) (x : Euc) : ℂ := ((1/denom a x : ℝ) : ℂ)
def rVal (a : ℝ) (j : Fin 2) (x : Euc) : ℂ := ((freq x j / denom a x : ℝ) : ℂ)*Complex.I
def fVal (j : Fin 2) (x : Euc) : ℂ := ((freq x j / Real.sqrt (denom 1 x) : ℝ) : ℂ)*Complex.I

theorem qVal_bound {a : ℝ} (ha : 0 < a) (x : Euc) : ‖qVal a x‖ ≤ 1/a^2 := by
  rw [qVal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg zero_le_one (denom_pos ha x).le)]
  exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha) (by unfold denom; linarith [sq_nonneg ‖freq x‖])

theorem freq_coord_bound (x : Euc) (j : Fin 2) : |freq x j| ≤ ‖freq x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (freq x) j

theorem rVal_bound {a : ℝ} (ha : 0 < a) (j : Fin 2) (x : Euc) : ‖rVal a j x‖ ≤ 1/a := by
  simp only [rVal,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (denom_pos ha x)]
  apply (div_le_div_iff₀ (denom_pos ha x) ha).2
  have h := freq_coord_bound x j
  have h' := mul_le_mul_of_nonneg_right h ha.le
  unfold denom
  nlinarith [sq_nonneg (‖freq x‖-a)]

theorem fVal_bound (j : Fin 2) (x : Euc) : ‖fVal j x‖ ≤ 1 := by
  simp only [fVal,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (Real.sqrt_pos.2 (denom_pos zero_lt_one x))]
  apply (div_le_one (Real.sqrt_pos.2 (denom_pos zero_lt_one x))).2
  apply (freq_coord_bound x j).trans
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (denom_pos zero_lt_one x).le]
  unfold denom
  linarith

theorem continuous_denom (a : ℝ) : Continuous (denom a) := by unfold denom freq; fun_prop

theorem continuous_freq_apply (j : Fin 2) : Continuous (fun x : Euc => freq x j) := by
  simp only [freq_apply]
  exact continuous_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).continuous

def qSymbol (a : ℝ) (ha : 0 < a) : Euc →ᵇ ℂ := boundedOf (qVal a)
  (Complex.continuous_ofReal.comp (continuous_const.div (continuous_denom a) (fun x => (denom_pos ha x).ne'))) _ (qVal_bound ha)
def rSymbol (a : ℝ) (ha : 0 < a) (j : Fin 2) : Euc →ᵇ ℂ := boundedOf (rVal a j)
  ((Complex.continuous_ofReal.comp ((continuous_freq_apply j).div (continuous_denom a) (fun x => (denom_pos ha x).ne'))).mul continuous_const) _ (rVal_bound ha j)
def fSymbol (j : Fin 2) : Euc →ᵇ ℂ := boundedOf (fVal j)
  ((Complex.continuous_ofReal.comp ((continuous_freq_apply j).div (continuous_denom 1).sqrt (fun x => (Real.sqrt_pos.2 (denom_pos zero_lt_one x)).ne'))).mul continuous_const) _ (fVal_bound j)

def qOp (a : ℝ) (ha : 0 < a) : H →L[ℂ] H := multiplier (qSymbol a ha)
def rOp (a : ℝ) (ha : 0 < a) (j : Fin 2) : H →L[ℂ] H := multiplier (rSymbol a ha j)
def diracCoord (j : Fin 2) : H →L[ℂ] H := multiplier (fSymbol j)

theorem qOp_norm (a : ℝ) (ha : 0 < a) : ‖qOp a ha‖ ≤ 1/a^2 :=
  (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le (by positivity)).2 (qVal_bound ha))
theorem rOp_norm (a : ℝ) (ha : 0 < a) (j : Fin 2) : ‖rOp a ha j‖ ≤ 1/a :=
  (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le (by positivity)).2 (rVal_bound ha j))
theorem diracCoord_norm (j : Fin 2) : ‖diracCoord j‖ ≤ 1 :=
  (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le zero_le_one).2 (fVal_bound j))

theorem qOp_star (a : ℝ) (ha : 0 < a) : star (qOp a ha) = qOp a ha := by
  rw [qOp,← multiplier_star]
  congr 1
  ext x
  simp [qSymbol,boundedOf_apply,qVal]

theorem diracCoord_star (j : Fin 2) : star (diracCoord j) = -diracCoord j := by
  change star (multiplierHom (fSymbol j)) = -multiplierHom (fSymbol j)
  rw [← map_star,← map_neg]
  congr 1
  ext x
  simp [fSymbol,boundedOf_apply,fVal]

theorem diracCoord_commute (i j : Fin 2) : Commute (diracCoord i) (diracCoord j) := by
  change multiplier (fSymbol i)*multiplier (fSymbol j) = multiplier (fSymbol j)*multiplier (fSymbol i)
  rw [← multiplier_mul,← multiplier_mul,mul_comm]

theorem diracCoord_square_sum : 1 + ∑ j, diracCoord j * diracCoord j = qOp 1 zero_lt_one := by
  change 1 + ∑ j, multiplierHom (fSymbol j)*multiplierHom (fSymbol j) = multiplierHom (qSymbol 1 zero_lt_one)
  simp only [← map_mul,← map_sum,← map_one multiplierHom,← map_add]
  congr 1
  ext x
  change 1 + ∑ j, (fVal j x)*(fVal j x) = qVal 1 x
  have h : Real.sqrt (denom 1 x) ^ 2 = denom 1 x := Real.sq_sqrt (denom_pos zero_lt_one x).le
  have he : ∑ j, fVal j x*fVal j x = -((‖freq x‖^2 / denom 1 x : ℝ):ℂ) := by
    rw [← freq_sum_sq x,Finset.sum_div,Complex.ofReal_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show fVal j x * fVal j x = ((freq x j/Real.sqrt (denom 1 x) : ℝ):ℂ)^2*Complex.I^2 by unfold fVal; ring,Complex.I_sq]
    rw [← Complex.ofReal_pow,div_pow,h]
    ring
  rw [he,qVal]
  push_cast
  field_simp [(show (denom 1 x : ℂ) ≠ 0 by exact_mod_cast (denom_pos zero_lt_one x).ne')]
  simp [denom]

end Bost.KK.Bott11.Plane

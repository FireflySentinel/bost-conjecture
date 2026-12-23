module

public import Bost.Amenable.HigsonKasparovDeformationMultiplication
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev L2 (E : Type*) [MeasureSpace E] := FunctionL2 E ℂ

def fourierEquiv : L2 E ≃ₗᵢ[ℂ] L2 E := Lp.fourierTransformₗᵢ E ℂ

def transfer (A : L2 E →L[ℂ] L2 E) : L2 E →L[ℂ] L2 E :=
  fourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

theorem transfer_repr (A : L2 E →L[ℂ] L2 E) (x : L2 E) : fourierEquiv (transfer A x) = A (fourierEquiv x) := by simp [transfer]

theorem transfer_mul (A B : L2 E →L[ℂ] L2 E) : transfer (A*B) = transfer A*transfer B := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_add (A B : L2 E →L[ℂ] L2 E) : transfer (A+B) = transfer A+transfer B := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_one : transfer (1 : L2 E →L[ℂ] L2 E) = 1 := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_smul (a : ℂ) (A : L2 E →L[ℂ] L2 E) : transfer (a • A) = a • transfer A := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_zero : transfer (0 : L2 E →L[ℂ] L2 E) = 0 := by
  ext1 x
  apply fourierEquiv.injective
  simp [transfer_repr]

theorem transfer_star (A : L2 E →L[ℂ] L2 E) : transfer (star A) = star (transfer A) := by
  rw [star_eq_adjoint (transfer A),eq_adjoint_iff]
  intro x y
  calc
    ⟪transfer (star A) x,y⟫_ℂ = ⟪fourierEquiv (transfer (star A) x),fourierEquiv y⟫_ℂ := (fourierEquiv.inner_map_map _ _).symm
    _ = ⟪fourierEquiv x,fourierEquiv (transfer A y)⟫_ℂ := by rw [transfer_repr,transfer_repr,star_eq_adjoint,adjoint_inner_left]
    _ = _ := fourierEquiv.inner_map_map _ _

theorem transfer_norm (A : L2 E →L[ℂ] L2 E) : ‖transfer A‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← fourierEquiv.norm_map (transfer A x),transfer_repr]
  simpa using A.le_opNorm (fourierEquiv x)

def multiplier (f : E →ᵇ ℂ) : L2 E →L[ℂ] L2 E := transfer (mulOp f)

theorem multiplier_ae (f : E →ᵇ ℂ) (x : L2 E) : ⇑(fourierEquiv (multiplier f x)) =ᵐ[volume] fun t => f t * fourierEquiv x t := by
  rw [multiplier,transfer_repr]
  exact mulOp_ae f _

theorem multiplier_mul (f g : E →ᵇ ℂ) : multiplier (f*g) = multiplier f * multiplier g := by simp [multiplier,mulOp_mul,transfer_mul]
theorem multiplier_add (f g : E →ᵇ ℂ) : multiplier (f+g) = multiplier f + multiplier g := by simp [multiplier,mulOp_add,transfer_add]
theorem multiplier_star (f : E →ᵇ ℂ) : multiplier (star f) = star (multiplier f) := by simp [multiplier,mulOp_star,transfer_star]
theorem multiplier_one : multiplier (E:=E) 1 = 1 := by simp [multiplier,mulOp_one,transfer_one]
theorem multiplier_smul (a : ℂ) (f : E →ᵇ ℂ) : multiplier (a • f) = a • multiplier f := by simp [multiplier,mulOp_smul,transfer_smul]
theorem multiplier_norm (f : E →ᵇ ℂ) : ‖multiplier f‖ ≤ ‖f‖ := (transfer_norm _).trans (mulOp_norm _)

def multiplierHom : (E →ᵇ ℂ) →⋆ₐ[ℂ] (L2 E →L[ℂ] L2 E) where
  toFun := multiplier
  map_one' := multiplier_one
  map_mul' := multiplier_mul
  map_zero' := by rw [multiplier,show mulOp (0 : E →ᵇ ℂ) = 0 from map_zero mulOpCLM,transfer_zero]
  map_add' := multiplier_add
  map_star' := multiplier_star
  commutes' a := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,multiplier_smul,multiplier_one]

def boundedOf {𝕜 : Type*} [RCLike 𝕜] (f : E → 𝕜) (hf : Continuous f) (M : ℝ) (hM : ∀ x,‖f x‖ ≤ M) : E →ᵇ 𝕜 :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (2*M) fun x y => by
    change dist (f x) (f y) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM x,hM y])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundedOf_apply {𝕜 : Type*} [RCLike 𝕜] (f : E → 𝕜) (hf : Continuous f) (M : ℝ) (hM : ∀ x,‖f x‖ ≤ M) (x : E) : boundedOf f hf M hM x = f x := rfl

end Bost.Amenable.HigsonKasparov.Deformation

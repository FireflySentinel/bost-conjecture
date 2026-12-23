module

public import Bost.Amenable.HigsonKasparovTwoPoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

@[expose] public noncomputable section

open scoped TensorProduct CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  [CompleteSpace (E ⊗[ℂ] F)]

abbrev TensorEnd := (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)

def firstTensor : (E →L[ℂ] E) →⋆ₐ[ℂ] TensorEnd E F where
  toFun T := T.rTensor F
  map_one' := ContinuousLinearMap.rTensor_one _
  map_zero' := ContinuousLinearMap.rTensor_zero _
  map_add' := ContinuousLinearMap.rTensor_add _
  map_mul' := ContinuousLinearMap.rTensor_mul _
  commutes' z := by
    change (algebraMap ℂ (E →L[ℂ] E) z).rTensor F = algebraMap ℂ _ z
    simp only [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.rTensor_smul,ContinuousLinearMap.rTensor_one]
  map_star' T := by
    exact (ContinuousLinearMap.adjoint_rTensor F T).symm

def secondTensor : (F →L[ℂ] F) →⋆ₐ[ℂ] TensorEnd E F where
  toFun T := T.lTensor E
  map_one' := ContinuousLinearMap.lTensor_one _
  map_zero' := ContinuousLinearMap.lTensor_zero _
  map_add' := ContinuousLinearMap.lTensor_add _
  map_mul' := ContinuousLinearMap.lTensor_mul _
  commutes' z := by
    change (algebraMap ℂ (F →L[ℂ] F) z).lTensor E = algebraMap ℂ _ z
    simp only [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.lTensor_smul,ContinuousLinearMap.lTensor_one]
  map_star' T := by
    exact (ContinuousLinearMap.adjoint_lTensor E T).symm

theorem tensorHoms_commute (S : E →L[ℂ] E) (T : F →L[ℂ] F) :
    Commute (secondTensor E F T) (firstTensor E F S) := by
  change T.lTensor E ∘L S.rTensor F = S.rTensor F ∘L T.lTensor E
  rw [ContinuousLinearMap.lTensor_comp_rTensor,ContinuousLinearMap.rTensor_comp_lTensor]

theorem secondTensor_apply (T : F →L[ℂ] F) (x : E) (y : F) :
    secondTensor E F T (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] T y := rfl

theorem firstTensor_apply (S : E →L[ℂ] E) (x : E) (y : F) :
    firstTensor E F S (x ⊗ₜ[ℂ] y) = S x ⊗ₜ[ℂ] y := rfl

end Bost.Amenable.HigsonKasparov

module

public import Bost.KK.External.TensorUnit
public import Bost.KK.External.IsometricStarEquiv

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace

namespace Bost.KK.External

universe u



variable (D : Type u) [NonUnitalCStarAlgebra D] [SeparableSpace D]

theorem unitTensorInverse_elem (a : ULift.{u} ℂ) (d : D) :
    unitTensorInverse D (shrinkUp (minimalElementary a d)) = a.down • d := by
  apply (unitEquiv D).injective
  change (unitEquiv D) ((unitEquiv D).symm (shrinkUp (minimalElementary a d))) = unitTensorHom D (a.down • d)
  rw [Equiv.apply_symm_apply]
  exact congrArg
    (fun x : MinimalTensor CUnit.{u} D => (shrinkUp x : Tensor CUnit.{u} D))
    (unitElementary_scalar D a d)

def unitTensorCoefficientEquiv : IsometricStarAlgebraEquiv ℂ (Tensor CUnit.{u} D) D := by
  let f := unitTensorInverse D
  let g := unitTensorHom D
  have hf : Function.LeftInverse g f := (unitEquiv D).apply_symm_apply
  have hg : Function.RightInverse g f := (unitEquiv D).symm_apply_apply
  have h := isometricStarEquivOfInverse f g hf hg
  exact h

theorem unitTensorCoefficientEquiv_apply (b : Tensor CUnit.{u} D) :
    (unitTensorCoefficientEquiv D).toLinearIsometryEquiv b = unitTensorInverse D b := rfl

end Bost.KK.External

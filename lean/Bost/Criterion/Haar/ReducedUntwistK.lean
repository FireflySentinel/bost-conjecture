module

public import Bost.LocallyCompact.HaarUntwistingK
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B]
  (e : IsometricStarAlgebraEquiv ℂ A B)

def isometricStarForward : A →ₙₐ[ℂ] B where
  __ := e.toLinearIsometryEquiv.toLinearEquiv.toLinearMap
  map_zero' := e.toLinearIsometryEquiv.map_zero
  map_mul' := e.map_mul

def isometricStarBackward : B →ₙₐ[ℂ] A where
  __ := e.toLinearIsometryEquiv.symm.toLinearEquiv.toLinearMap
  map_zero' := e.toLinearIsometryEquiv.symm.map_zero
  map_mul' := e.symm_map_mul

theorem continuous_isometricStarForward : Continuous (isometricStarForward e) :=
  e.toLinearIsometryEquiv.continuous

theorem continuous_isometricStarBackward : Continuous (isometricStarBackward e) :=
  e.toLinearIsometryEquiv.symm.continuous

theorem isometricStarBackward_forward :
    (isometricStarBackward e).comp (isometricStarForward e) = NonUnitalAlgHom.id ℂ A :=
  NonUnitalAlgHom.ext e.toLinearIsometryEquiv.symm_apply_apply

theorem isometricStarForward_backward :
    (isometricStarForward e).comp (isometricStarBackward e) = NonUnitalAlgHom.id ℂ B :=
  NonUnitalAlgHom.ext e.toLinearIsometryEquiv.apply_symm_apply

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem isometricStarForward_K_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (isometricStarForward e) (continuous_isometricStarForward e) j) :=
  (CoefficientUntwisting.nonUnitalK_equiv_of_inverse j
    (isometricStarForward e) (isometricStarBackward e) (continuous_isometricStarForward e)
    (continuous_isometricStarBackward e) (isometricStarBackward_forward e) (isometricStarForward_backward e)).bijective

theorem isometricStarBackward_K_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (isometricStarBackward e) (continuous_isometricStarBackward e) j) :=
  (CoefficientUntwisting.nonUnitalK_equiv_of_inverse j
    (isometricStarBackward e) (isometricStarForward e) (continuous_isometricStarBackward e)
    (continuous_isometricStarForward e) (isometricStarForward_backward e) (isometricStarBackward_forward e)).bijective

end Bost.Criterion.Haar

module

public import Bost.Amenable.HigsonKasparovAffineCenterCovariance
public import Bost.Amenable.HigsonKasparovAffineCovariance

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def finiteStageEmbedding {P Q : FiniteAffineStage H} (h : P ≤ Q) :
    RealVec (finiteAffineDim H P) →ₗᵢ[ℝ] RealVec (finiteAffineDim H Q) :=
  ((adaptedToStandardCoordinates P Q h).linearIsometryEquiv.toLinearIsometry).comp
    (leftCoordinateIncl (finiteAffineDim H P) (finiteAffineComplementDim H P Q))

def finiteStageOffset {P Q : FiniteAffineStage H} (h : P ≤ Q) : RealVec (finiteAffineDim H Q) :=
  adaptedToStandardCoordinates P Q h 0

omit [CompleteSpace H] in
theorem finiteStageEmbedding_affine {P Q : FiniteAffineStage H} (h : P ≤ Q)
    (x : RealVec (finiteAffineDim H P)) :
    adaptedToStandardCoordinates P Q h (leftCoordinateIncl _ _ x) =
      finiteStageEmbedding h x+finiteStageOffset h := realAffineIso_apply _ _

omit [CompleteSpace H] in
theorem finiteStageOffset_intrinsic {P Q : FiniteAffineStage H} (h : P ≤ Q) :
    (finiteAffineIncl H Q (finiteStageOffset h) : H) + (finiteAffineOrigin H Q : H) =
      (finiteAffineOrigin H P : H) := by
  have he := affineAdaptedCoordinates_apply P Q h 0
  rw [map_zero,finiteAffineChart_apply,finiteAffineChart_apply, map_zero (finiteAffineLinearChart H P),Submodule.coe_zero,zero_add] at he
  exact he

omit [CompleteSpace H] in
theorem finiteStageEmbedding_intrinsic {P Q : FiniteAffineStage H} (h : P ≤ Q) :
    (finiteAffineIncl H Q).comp (finiteStageEmbedding h) = finiteAffineIncl H P := by
  apply LinearIsometry.ext
  intro x
  have he := affineAdaptedCoordinates_apply P Q h x
  rw [finiteStageEmbedding_affine,finiteAffineChart_apply,finiteAffineChart_apply,map_add,Submodule.coe_add] at he
  have hb := finiteStageOffset_intrinsic h
  change finiteAffineIncl H Q (finiteStageEmbedding h x) + finiteAffineIncl H Q (finiteStageOffset h) +
    (finiteAffineOrigin H Q : H) = finiteAffineIncl H P x + (finiteAffineOrigin H P : H) at he
  rw [add_assoc,hb] at he
  exact add_right_cancel he

theorem finiteAffineCenterProjection_compatible {P Q : FiniteAffineStage H} (h : P ≤ Q) (z : Center H) :
    affineCenterProjection (finiteStageEmbedding h) (finiteStageOffset h) (finiteAffineCenterProjection H Q z) =
      finiteAffineCenterProjection H P z := by
  rw [finiteAffineCenterProjection,affineCenterProjection_comp,finiteStageEmbedding_intrinsic,finiteStageOffset_intrinsic]
  rfl

omit [CompleteSpace H] in
theorem finiteAffineTransition_center {P Q : FiniteAffineStage H} (h : P ≤ Q)
    (f : C₀(Center (RealVec (finiteAffineDim H P)),ℂ)) :
    finiteAffineTransition h (stageCenterFunction f) =
      stageCenterFunction (affineCenterPullHom (finiteStageEmbedding h) (finiteStageOffset h) f) := by
  let e := adaptedToStandardCoordinates P Q h
  let m := finiteAffineDim H P
  let n := finiteAffineComplementDim H P Q
  change stageOfAffineIso e (stageTransition m n (stageCenterFunction f)) = _
  rw [stageTransition_center,stageOfAffineIso_center]
  apply congrArg stageCenterFunction
  apply ZeroAtInftyContinuousMap.ext
  intro z
  rw [affineCenterPullHom_apply,pullCenterFunction_apply,← affineCenterProjection_zero,affineCenterProjection_comp,map_zero,zero_add,
    affineCenterPullHom_apply]
  rfl

end Bost.Amenable.HigsonKasparov

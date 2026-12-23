module
public import Bost.KK.BottOscillatorActual
public import Bost.KK.BottOscillatorPhase
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

def actualPhase : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 := transport 𝕜 (phaseTransform 𝕜)

theorem actualPhase_selfAdjoint (x y : ActualSpace 𝕜) : ⟪actualPhase 𝕜 x,y⟫_𝕜 = ⟪x,actualPhase 𝕜 y⟫_𝕜 := by
  calc
    _ = ⟪actualEquiv 𝕜 (actualPhase 𝕜 x),actualEquiv 𝕜 y⟫_𝕜 := (actualEquiv_inner 𝕜 _ _).symm
    _ = ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 (actualPhase 𝕜 y)⟫_𝕜 := by simp only [actualPhase,actualEquiv_transport,phaseTransform_selfAdjoint]
    _ = _ := actualEquiv_inner 𝕜 _ _

theorem actualPhase_odd : actualGrading 𝕜 * actualPhase 𝕜 = -(actualPhase 𝕜 * actualGrading 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (actualGrading 𝕜 (actualPhase 𝕜 x)) = actualEquiv 𝕜 (-actualPhase 𝕜 (actualGrading 𝕜 x))
  simp only [actualPhase,actualGrading,actualEquiv_transport,map_neg]
  exact congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (phaseTransform_odd 𝕜)

theorem actualPhase_vacuum : actualPhase 𝕜 (actualVacuum 𝕜) = 0 := by
  apply (actualEquiv 𝕜).injective
  simp only [actualPhase,actualVacuum,actualEquiv_transport,LinearIsometryEquiv.apply_symm_apply,phaseTransform_vacuum,map_zero]

theorem actualPhase_square : actualPhase 𝕜 * actualPhase 𝕜 =
    1-InnerProductSpace.rankOne 𝕜 (actualVacuum 𝕜) (actualVacuum 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (actualPhase 𝕜 (actualPhase 𝕜 x)) =
    actualEquiv 𝕜 (x-⟪actualVacuum 𝕜,x⟫_𝕜 • actualVacuum 𝕜)
  have h := congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (phaseTransform_square 𝕜)
  change phaseTransform 𝕜 (phaseTransform 𝕜 (actualEquiv 𝕜 x)) =
    actualEquiv 𝕜 x - ⟪vacuum 𝕜,actualEquiv 𝕜 x⟫_𝕜 • vacuum 𝕜 at h
  have hi := actualEquiv_inner 𝕜 (actualVacuum 𝕜) x
  rw [actualVacuum,LinearIsometryEquiv.apply_symm_apply] at hi
  simp only [actualPhase,actualEquiv_transport,map_sub,map_smul,← hi,actualVacuum,LinearIsometryEquiv.apply_symm_apply]
  exact h

theorem actualPhaseDifference_compact : IsCompactOperator (actualPhase 𝕜 - actualTransform 𝕜) := by
  have he : actualPhase 𝕜 - actualTransform 𝕜 = transport 𝕜 (phaseTransform 𝕜 - boundedTransform 𝕜) := by
    apply ContinuousLinearMap.ext
    intro x
    apply (actualEquiv 𝕜).injective
    change actualEquiv 𝕜 (actualPhase 𝕜 x-actualTransform 𝕜 x) = actualEquiv 𝕜 (transport 𝕜 (phaseTransform 𝕜-boundedTransform 𝕜) x)
    simp only [map_sub,actualPhase,actualTransform,actualEquiv_transport,sub_apply]
  rw [he]
  exact transport_compact 𝕜 _ (phaseDifference_compact 𝕜)

end Bost.KK.BottOscillator

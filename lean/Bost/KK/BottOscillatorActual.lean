module
public import Bost.KK.BottOscillatorTransport
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency true in
theorem actualEquiv_inner (x y : ActualSpace 𝕜) : ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 y⟫_𝕜=⟪x,y⟫_𝕜 := by
  exact @LinearIsometryEquiv.inner_map_map 𝕜 (ActualSpace 𝕜) _ _
    (PiLp.innerProductSpace (fun _ : SpinPair => EuclideanL2 𝕜)) (OscillatorSpace 𝕜) _
    (@lp.instInnerProductSpace Level 𝕜 _ (fun n => ↥(Block 𝕜 n)) (fun n => inferInstance)
      (fun n => Submodule.innerProductSpace (Block 𝕜 n))) (actualEquiv 𝕜) x y

theorem actualTransform_selfAdjoint (x y : ActualSpace 𝕜) : ⟪actualTransform 𝕜 x,y⟫_𝕜 = ⟪x,actualTransform 𝕜 y⟫_𝕜 := by
  calc
    _ = ⟪actualEquiv 𝕜 (actualTransform 𝕜 x),actualEquiv 𝕜 y⟫_𝕜 := (actualEquiv_inner 𝕜 _ _).symm
    _ = ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 (actualTransform 𝕜 y)⟫_𝕜 := by simp only [actualTransform,actualEquiv_transport,boundedTransform_selfAdjoint]
    _ = _ := actualEquiv_inner 𝕜 _ _

theorem actualGrading_selfAdjoint (x y : ActualSpace 𝕜) : ⟪actualGrading 𝕜 x,y⟫_𝕜 = ⟪x,actualGrading 𝕜 y⟫_𝕜 := by
  calc
    _ = ⟪actualEquiv 𝕜 (actualGrading 𝕜 x),actualEquiv 𝕜 y⟫_𝕜 := (actualEquiv_inner 𝕜 _ _).symm
    _ = ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 (actualGrading 𝕜 y)⟫_𝕜 := by simp only [actualGrading,actualEquiv_transport,grading_selfAdjoint]
    _ = _ := actualEquiv_inner 𝕜 _ _

theorem actualGrading_square : actualGrading 𝕜 * actualGrading 𝕜=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (actualGrading 𝕜 (actualGrading 𝕜 x))=actualEquiv 𝕜 x
  simp only [actualGrading,actualEquiv_transport]
  exact congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (grading_square 𝕜)

theorem actualTransform_odd : actualGrading 𝕜 * actualTransform 𝕜=-(actualTransform 𝕜 * actualGrading 𝕜) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (actualGrading 𝕜 (actualTransform 𝕜 x))=actualEquiv 𝕜 (-actualTransform 𝕜 (actualGrading 𝕜 x))
  simp only [actualTransform,actualGrading,actualEquiv_transport,map_neg]
  exact congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (boundedTransform_odd 𝕜)

theorem actualTransform_defect : 1-actualTransform 𝕜 * actualTransform 𝕜=actualQ 𝕜 1 zero_lt_one := by
  apply ContinuousLinearMap.ext
  intro x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (x-actualTransform 𝕜 (actualTransform 𝕜 x))=actualEquiv 𝕜 (actualQ 𝕜 1 zero_lt_one x)
  simp only [actualTransform,actualQ,map_sub,actualEquiv_transport]
  exact congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (boundedTransform_defect 𝕜)

theorem actualTransform_defect_compact : IsCompactOperator ((1 : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)-actualTransform 𝕜 * actualTransform 𝕜) := by
  rw [actualTransform_defect]; exact actualQ_compact 𝕜 1 zero_lt_one

def actualVacuum : ActualSpace 𝕜 := (actualEquiv 𝕜).symm (vacuum 𝕜)

theorem actualVacuum_norm : ‖actualVacuum 𝕜‖=1 := by rw [actualVacuum,(actualEquiv 𝕜).symm.norm_map,vacuum_norm]

theorem actualTransform_ker_iff (x : ActualSpace 𝕜) : actualTransform 𝕜 x=0 ↔ ∃ c : 𝕜, x=c • actualVacuum 𝕜 := by
  constructor
  · intro h
    have he : boundedTransform 𝕜 (actualEquiv 𝕜 x)=0 := by
      simpa only [actualTransform,actualEquiv_transport,map_zero] using congrArg (actualEquiv 𝕜) h
    obtain ⟨c,hc⟩ := (boundedTransform_ker_iff 𝕜 _).1 he
    refine ⟨c,(actualEquiv 𝕜).injective ?_⟩
    rw [map_smul,actualVacuum,LinearIsometryEquiv.apply_symm_apply,hc]
  · rintro ⟨c,rfl⟩
    apply (actualEquiv 𝕜).injective
    simp [actualTransform,actualVacuum,map_smul,boundedTransform_vacuum]

theorem actualVacuum_even : actualGrading 𝕜 (actualVacuum 𝕜)=actualVacuum 𝕜 := by
  apply (actualEquiv 𝕜).injective
  simp only [actualGrading,actualVacuum,actualEquiv_transport,LinearIsometryEquiv.apply_symm_apply,vacuum_even]

end Bost.KK.BottOscillator

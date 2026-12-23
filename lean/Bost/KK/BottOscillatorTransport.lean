module
public import Bost.KK.BottOscillatorKernel
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

def transport (T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  (actualEquiv 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (actualEquiv 𝕜).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem actualEquiv_transport (T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) (x : ActualSpace 𝕜) :
    actualEquiv 𝕜 (transport 𝕜 T x) = T (actualEquiv 𝕜 x) := (actualEquiv 𝕜).apply_symm_apply _

theorem transport_norm (T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) : ‖transport 𝕜 T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (transport 𝕜 T) (norm_nonneg T)
  intro x
  change ‖(actualEquiv 𝕜).symm (T (actualEquiv 𝕜 x))‖ ≤ _
  rw [(actualEquiv 𝕜).symm.norm_map]
  exact (T.le_opNorm _).trans_eq (by rw [(actualEquiv 𝕜).norm_map])

theorem transport_compact (T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜) (h : IsCompactOperator T) :
    IsCompactOperator (transport 𝕜 T) := by
  exact (h.comp_clm (actualEquiv 𝕜).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (actualEquiv 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap

def actualTransform : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 := transport 𝕜 (boundedTransform 𝕜)
def actualGrading : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 := transport 𝕜 (grading 𝕜)
def actualQ (a : ℝ) (ha : 0<a) : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 := transport 𝕜 (Q 𝕜 a ha)
def actualR (a : ℝ) (ha : 0<a) : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 := transport 𝕜 (R 𝕜 a ha)

theorem actualQ_compact (a : ℝ) (ha : 0<a) : IsCompactOperator (actualQ 𝕜 a ha) := transport_compact 𝕜 _ (Q_compact 𝕜 a ha)
theorem actualR_compact (a : ℝ) (ha : 0<a) : IsCompactOperator (actualR 𝕜 a ha) := transport_compact 𝕜 _ (R_compact 𝕜 a ha)
theorem actualQ_norm (a : ℝ) (ha : 0<a) : ‖actualQ 𝕜 a ha‖ ≤ (a^2)⁻¹ := (transport_norm 𝕜 _).trans (Q_norm 𝕜 a ha)
theorem actualR_norm (a : ℝ) (ha : 0<a) : ‖actualR 𝕜 a ha‖ ≤ a⁻¹ := (transport_norm 𝕜 _).trans (R_norm 𝕜 a ha)

end Bost.KK.BottOscillator

module
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public noncomputable section
namespace Bost.KK.BottDirac
variable {K E A D : Type*} [NormedField K] [AddCommGroup E] [Module K E]
  [NormedAddCommGroup A] [NormedSpace K A] [NormedAddCommGroup D] [NormedSpace K D] [CompleteSpace D]
def denseLinearExtension (f : E →ₗ[K] A) (g : E →ₗ[K] D) : A →L[K] D :=
  g.extendOfNorm f
theorem denseLinearExtension_apply (f : E →ₗ[K] A) (g : E →ₗ[K] D)
    (hd : DenseRange f) (hn : ∀ x, ‖g x‖ ≤ ‖f x‖) (x : E) :
    denseLinearExtension f g (f x) = g x :=
  LinearMap.extendOfNorm_eq hd ⟨1,fun x => by simpa only [one_mul] using hn x⟩ x
theorem denseLinearExtension_norm (f : E →ₗ[K] A) (g : E →ₗ[K] D)
    (hd : DenseRange f) (hn : ∀ x, ‖g x‖ ≤ ‖f x‖) (x : A) :
    ‖denseLinearExtension f g x‖ ≤ ‖x‖ := by
  change ‖g.extendOfNorm f x‖ ≤ ‖x‖
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le (e:=f) (f:=g) hd 1
    (fun x => by simpa only [one_mul] using hn x) x

structure DenseLinearExtensionData (f : E →ₗ[K] A) (g : E →ₗ[K] D) where
  map : A →L[K] D
  agrees : ∀ x, map (f x) = g x
  bounded : ∀ x, ‖map x‖ ≤ ‖x‖

def denseLinearExtensionData (f : E →ₗ[K] A) (g : E →ₗ[K] D)
    (hd : DenseRange f) (hn : ∀ x, ‖g x‖ ≤ ‖f x‖) : DenseLinearExtensionData f g where
  map := denseLinearExtension f g
  agrees := denseLinearExtension_apply f g hd hn
  bounded := denseLinearExtension_norm f g hd hn

end Bost.KK.BottDirac

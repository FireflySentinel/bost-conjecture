module

public import Bost.KK.BottDirac.Spinor
public import Bost.KK.BottOscillatorActual

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottClifford

namespace Bost.KK.BottConnection

open BottDirac BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

def inject (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) : HS 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : SpinPair => EuclideanL2 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : SpinPair => (v i.2 • mulOp f).comp (PiLp.proj 2 (fun _ : Spin => EucL2 𝕜) i.1))

theorem inject_apply (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (x : HS 𝕜) (i : SpinPair) :
    inject 𝕜 v f x i = v i.2 • mulOp f (x i.1) := by
  simp [inject]

theorem inject_comp_rep (v : EuclideanSpace 𝕜 Spin) (f g : Euc →ᵇ 𝕜) :
    (inject 𝕜 v f).comp (rep 𝕜 g) = inject 𝕜 v (f*g) := by
  ext1 x
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.comp_apply,inject_apply,rep,tensorMat_one_apply,mulOp_mul]
  rfl

theorem inject_inner (v w : EuclideanSpace 𝕜 Spin) (f g : Euc →ᵇ 𝕜) (x y : HS 𝕜) :
    ⟪inject 𝕜 v f x, inject 𝕜 w g y⟫_𝕜 =
      ⟪v,w⟫_𝕜 * ⟪rep 𝕜 f x, rep 𝕜 g y⟫_𝕜 := by
  simp only [PiLp.inner_apply, inject_apply, inner_smul_left, inner_smul_right, rep, tensorMat_one_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp_rw [RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Bost.KK.BottConnection

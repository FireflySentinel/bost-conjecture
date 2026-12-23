module
public import Bost.KK.BottConnectionLinear
public import Bost.KK.BottDirac.SpinorCore
public import Bost.KK.BottOscillatorCore
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
@[expose] public section
noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.L2Operator Kronecker SchwartzMap ContDiff BoundedContinuousFunction
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottClifford Amenable
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

def positionBCF (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (i : Fin 8) : Euc →ᵇ 𝕜 :=
  _root_.ofCompactSupport (fun x => (x i : 𝕜)*f x)
    ((RCLike.continuous_ofReal.comp (continuous_coord i)).mul f.continuous)
    (HasCompactSupport.mul_left hf)

def derivativeBCF (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (i : Fin 8) : Euc →ᵇ 𝕜 :=
  _root_.ofCompactSupport (fun x => fderiv ℝ f x (basisDir i))
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hf.fderiv_apply ℝ (basisDir i))

@[simp] theorem positionBCF_apply (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (i : Fin 8) (x : Euc) :
    positionBCF 𝕜 f hf i x=(x i:𝕜)*f x := rfl

@[simp] theorem derivativeBCF_apply (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (i : Fin 8) (x : Euc) :
    derivativeBCF 𝕜 f hf hs i x=fderiv ℝ f x (basisDir i) := rfl

theorem positionBCF_compactSupport (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (i : Fin 8) :
    HasCompactSupport (positionBCF 𝕜 f hf i) := HasCompactSupport.mul_left hf

theorem derivativeBCF_compactSupport (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (i : Fin 8) :
    HasCompactSupport (derivativeBCF 𝕜 f hf hs i) := hf.fderiv_apply ℝ (basisDir i)

theorem derivativeBCF_hasLineDerivAt (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (i : Fin 8) (x : Euc) :
    HasLineDerivAt ℝ f (derivativeBCF 𝕜 f hf hs i x) x (basisDir i) := by
  rw [derivativeBCF_apply]
  exact (hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _

theorem inject_spinEmbed_ae (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (j : SpinPair) :
    ⇑(inject 𝕜 w f (spinEmbed 𝕜 u) j) =ᵐ[volume] fun x => w j.2 * (f x * u j.1 x) := by
  rw [inject_apply,spinEmbed_apply]
  filter_upwards [Lp.coeFn_smul (w j.2) (mulOp f ((u j.1).toLp 2)),
    mulOp_ae f ((u j.1).toLp 2),(u j.1).coeFn_toLp 2] with x h h' h''
  rw [h,Pi.smul_apply,h',h'',smul_eq_mul]

theorem fullInner_integral {v w : ActualSpace 𝕜} {u z : Eu 8→SpinSpace 𝕜}
    (hu : ∀ j : SpinPair, ⇑(v j) =ᵐ[volume] fun x => u x j)
    (hz : ∀ j : SpinPair, ⇑(w j) =ᵐ[volume] fun x => z x j) :
    ⟪v,w⟫_𝕜=∫ x,⟪u x,z x⟫_𝕜 := by
  have he (j : SpinPair) : (fun x : Eu 8 => ⟪(v j) x,(w j) x⟫_𝕜) =ᵐ[volume] fun x => ⟪u x j,z x j⟫_𝕜 := by
    filter_upwards [hu j,hz j] with x h h'
    rw [h,h']
  have hint (j : SpinPair) : Integrable (fun x : Eu 8 => ⟪u x j,z x j⟫_𝕜) := (MeasureTheory.L2.integrable_inner (v j) (w j)).congr (he j)
  rw [PiLp.inner_apply]
  simp_rw [MeasureTheory.L2.inner_def]
  rw [show (fun x => ⟪u x,z x⟫_𝕜) = (fun x => ∑ j : SpinPair, ⟪u x j,z x j⟫_𝕜) from funext (fun x => PiLp.inner_apply _ _),integral_finsetSum _ (fun j _ => hint j)]
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae (he j)

end Bost.KK.BottConnection

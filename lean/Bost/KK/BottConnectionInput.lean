module
public import Bost.KK.BottConnectionPointwise
public import Bost.KK.BottDirac.SpinorCore
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ContDiff BoundedContinuousFunction SchwartzMap
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottClifford Amenable
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

def spinValue (u : SpinSC 𝕜) (x : Euc) : EuclideanSpace 𝕜 Spin :=
  WithLp.toLp 2 (fun j => u j x)

@[simp] theorem spinValue_apply (u : SpinSC 𝕜) (x : Euc) (j : Spin) :
    spinValue 𝕜 u x j = u j x := rfl

def spinPartial (i : Fin 8) (u : SpinSC 𝕜) : SpinSC 𝕜 := fun j => derivR 𝕜 i (u j)

theorem spinValue_continuous (u : SpinSC 𝕜) : Continuous (spinValue 𝕜 u) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => (u i).continuous)

theorem spinValue_hasLineDerivAt (i : Fin 8) (u : SpinSC 𝕜) (x : Euc) :
    HasLineDerivAt ℝ (spinValue 𝕜 u) (spinValue 𝕜 (spinPartial 𝕜 i u) x) x (basisDir i) := by
  let L : (Spin → 𝕜) →L[ℝ] EuclideanSpace 𝕜 Spin :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Spin => 𝕜)).symm.toContinuousLinearMap
  have h (j : Spin) : HasLineDerivAt ℝ (u j) (derivR 𝕜 i (u j) x) x (basisDir i) := by
    rw [derivR,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (u j).differentiableAt.hasFDerivAt.hasLineDerivAt _
  unfold HasLineDerivAt at h ⊢
  have he : HasDerivAt (fun t : ℝ => fun j : Spin => u j (x+t • basisDir i))
      (fun j : Spin => derivR 𝕜 i (u j) x) 0 := hasDerivAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivAt 0 he

def inputValue (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (x : Euc) : SpinSpace 𝕜 :=
  spinTensorCLM 𝕜 w (f x • spinValue 𝕜 u x)

def inputPartial (w : EuclideanSpace 𝕜 Spin) (f df : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (i : Fin 8) (x : Euc) :
    SpinSpace 𝕜 :=
  inputValue 𝕜 w df u x + inputValue 𝕜 w f (spinPartial 𝕜 i u) x

theorem inputValue_continuous (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) :
    Continuous (inputValue 𝕜 w f u) :=
  (spinTensorCLM 𝕜 w).continuous.comp (f.continuous.smul (spinValue_continuous 𝕜 u))

theorem inputValue_compactSupport (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (u : SpinSC 𝕜) : HasCompactSupport (inputValue 𝕜 w f u) :=
  hf.mono (fun x hx => by
    by_contra h
    have hf0 : f x=0 := Function.notMem_support.mp h
    exact hx (by change spinTensorCLM 𝕜 w (f x • spinValue 𝕜 u x) = 0; rw [hf0,zero_smul,map_zero]))

theorem inputValue_memLp (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (u : SpinSC 𝕜) : MemLp (inputValue 𝕜 w f u) 2 volume :=
  (inputValue_continuous 𝕜 w f u).memLp_of_hasCompactSupport (inputValue_compactSupport 𝕜 w f hf u)

theorem inputPartial_memLp (w : EuclideanSpace 𝕜 Spin) (f df : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (hdf : HasCompactSupport df) (u : SpinSC 𝕜) (i : Fin 8) :
    MemLp (inputPartial 𝕜 w f df u i) 2 volume :=
  (inputValue_memLp 𝕜 w df hdf u).add (inputValue_memLp 𝕜 w f hf (spinPartial 𝕜 i u))

theorem inputValue_hasLineDerivAt (w : EuclideanSpace 𝕜 Spin) (f df : Euc →ᵇ 𝕜)
    (u : SpinSC 𝕜) (i : Fin 8) (x : Euc)
    (hf : HasLineDerivAt ℝ f (df x) x (basisDir i)) :
    HasLineDerivAt ℝ (inputValue 𝕜 w f u) (inputPartial 𝕜 w f df u i x) x (basisDir i) := by
  have hu := spinValue_hasLineDerivAt 𝕜 i u x
  unfold HasLineDerivAt at hf hu ⊢
  have h := hf.smul hu
  convert ((spinTensorCLM 𝕜 w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h using 1
  · funext t
    rfl
  · simp only [zero_smul,add_zero,coe_restrictScalars']
    change inputValue 𝕜 w df u x + inputValue 𝕜 w f (spinPartial 𝕜 i u) x =
      spinTensorCLM 𝕜 w (f x • spinValue 𝕜 (spinPartial 𝕜 i u) x + df x • spinValue 𝕜 u x)
    rw [map_add,add_comm]
    rfl

theorem spinValue_deriv (u : SpinSC 𝕜) (x : Euc) :
    spinValue 𝕜 (spinDeriv 𝕜 u) x =
      ∑ i : Fin 8, spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 (spinPartial 𝕜 i u) x) := by
  apply PiLp.ext
  intro j
  rw [spinValue_apply,spinDeriv]
  have h := map_sum (PiLp.proj (𝕜:=𝕜) 2 (fun _ : Spin => 𝕜) j)
    (fun i : Fin 8 => spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 (spinPartial 𝕜 i u) x)) Finset.univ
  rw [show (∑ i : Fin 8, spinMatrixOp 𝕜 (BottClifford.D 𝕜 i)
    (spinValue 𝕜 (spinPartial 𝕜 i u) x)) j =
      ∑ i : Fin 8, spinMatrixOp 𝕜 (BottClifford.D 𝕜 i)
        (spinValue 𝕜 (spinPartial 𝕜 i u) x) j from h]
  simp only [sum_apply,smul_apply,spinMatrixOp_apply,spinValue_apply,spinPartial,smul_eq_mul]

theorem inputValue_apply (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (x : Euc) (j : SpinPair) :
    inputValue 𝕜 w f u x j = w j.2*(f x*u j.1 x) := by
  simp only [inputValue,spinTensorCLM_apply,spinTensor_apply,PiLp.smul_apply,spinValue_apply,smul_eq_mul]
  ring

theorem Xop_inputValue (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (x : Euc) (i : Fin 8) :
    Xop 𝕜 i (inputValue 𝕜 w f u x) = inputValue 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) f u x := by
  simp only [inputValue,spinTensorCLM_apply,Xop_spinTensor]

theorem Yop_inputValue (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (x : Euc)
    (i : Fin 8) (ε : 𝕜) (hw : betaGamma 𝕜 w=ε • w) :
    Yop 𝕜 i (inputValue 𝕜 w f u x) =
      (-ε) • spinTensorCLM 𝕜 w (f x • spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) := by
  simp only [inputValue,spinTensorCLM_apply,Yop_spinTensor 𝕜 i _ w ε hw,map_smul]
  rw [smul_comm]

end Bost.KK.BottConnection

module

public import Bost.KK.BottProductCoordinates
public import Bost.KK.BottConnection
public import Bost.KK.BottTensorMixed

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction

namespace Bost.KK.BottProduct

open Analytic Statement Criterion.Universal Suspension BottClifford BottDirac BottOscillator
open BottTensor BottConnection

universe u v
variable {𝕜 : Type} [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

def spinInject (i : Spin) : HS 𝕜 →L[𝕜] ActualSpace 𝕜 := inject 𝕜 (EuclideanSpace.basisFun Spin 𝕜 i) 1

theorem spinInject_apply (i : Spin) (d : HS 𝕜) (j : SpinPair) :
    spinInject (𝕜:=𝕜) i d j = if i = j.2 then d j.1 else 0 := by
  rw [spinInject,inject_apply,mulOp_one,one_apply_eq_self]
  have hb : (EuclideanSpace.basisFun Spin 𝕜 i) j.2 = if i = j.2 then 1 else 0 := by
    rw [← EuclideanSpace.basisFun_inner]
    simpa only [eq_comm] using (orthonormal_iff_ite.mp (EuclideanSpace.basisFun Spin 𝕜).orthonormal j.2 i)
  rw [hb]
  split <;> simp

def spinExtract (i : Spin) : ActualSpace 𝕜 →L[𝕜] HS 𝕜 :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Spin => EucL2 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Spin => PiLp.proj 2 (fun _ : SpinPair => EucL2 𝕜) (j,i))

theorem spinExtract_apply (i : Spin) (x : ActualSpace 𝕜) (j : Spin) :
    spinExtract (𝕜:=𝕜) i x j = x (j,i) := by simp [spinExtract]

theorem spinInject_adjoint_extract (i : Spin) : (spinInject (𝕜:=𝕜) i).adjoint = spinExtract i := by
  have h : spinInject (𝕜:=𝕜) i = (spinExtract i).adjoint := by
    rw [eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply,spinInject_apply,spinExtract_apply]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      have hk' : i ≠ k := Ne.symm hk
      simp [hk']
    · simp
  rw [h,adjoint_adjoint]

theorem sum_spinInject_extract (x : ActualSpace 𝕜) :
    ∑ i : Spin, spinInject i (spinExtract i x) = x := by
  apply PiLp.ext
  intro ⟨j,k⟩
  change (PiLp.proj (𝕜:=𝕜) 2 (fun _ : SpinPair => EucL2 𝕜) (j,k)) (∑ i : Spin, spinInject i (spinExtract i x)) = _
  rw [map_sum]
  change ∑ i : Spin, spinInject i (spinExtract i x) (j,k) = _
  simp only [spinInject_apply,spinExtract_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} 𝕜 G)
local notation "A" => X.alg.carrier
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

def spinInjectAmp (i : Spin) : (N).V →L[𝕜] (P).V :=
  mixedAmp D K A M (spinInject (𝕜:=𝕜) i)

theorem spinInjectAmp_orthogonal (i j : Spin) (x y : (N).V) :
    (P).inner (spinInjectAmp X i x) (spinInjectAmp X j y) =
      if i = j then (N).inner x y else 0 := by
  rw [spinInjectAmp,mixedAmp_adjoint,spinInject_adjoint_extract]
  have he : (mixedAmp K D A M (spinExtract (𝕜:=𝕜) i)).comp (spinInjectAmp X j) =
      if i = j then 1 else 0 := by
    apply HilbertTensor.ext_tmul M D
    intro d b
    rw [comp_apply,spinInjectAmp,mixedAmp_tmul,mixedAmp_tmul]
    have hd : spinExtract i (spinInject j d) = if i = j then d else 0 := by
      apply PiLp.ext
      intro k
      simp only [spinExtract_apply,spinInject_apply]
      split <;> simp_all [eq_comm]
    rw [hd]
    split <;> simp_all
  change (N).inner x (((mixedAmp K D A M (spinExtract (𝕜:=𝕜) i)).comp (spinInjectAmp X j)) y) = _
  rw [he]
  split <;> simp

theorem sum_spinInjectAmp_extract (x : (P).V) :
    ∑ i : Spin, spinInjectAmp X i (mixedAmp K D A M (spinExtract (𝕜:=𝕜) i) x) = x := by
  have h : ∑ i : Spin, (spinInjectAmp X i).comp (mixedAmp K D A M (spinExtract (𝕜:=𝕜) i)) = 1 := by
    apply HilbertTensor.ext_tmul M K
    intro z a
    simp only [sum_apply,comp_apply,spinInjectAmp,one_apply_eq_self]
    calc
      _ = ∑ i : Spin, HilbertTensor.tmul M K (spinInject i (spinExtract i z)) a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mixedAmp_tmul K D A M,mixedAmp_tmul D K A M]
      _ = _ := by rw [← sum_apply,← map_sum,sum_spinInject_extract]
  have he := congrArg (fun T : (P).V →L[𝕜] (P).V => T x) h
  simpa only [sum_apply,comp_apply,one_apply_eq_self] using he

end Bost.KK.BottProduct

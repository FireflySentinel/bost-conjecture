module

public import Bost.KK.BottProductInjections
public import Bost.KK.BottDirac.CoefficientRepBase

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction

namespace Bost.KK.BottProduct

open Analytic Statement Criterion.Universal Suspension BottClifford BottDirac BottOscillator
open BottTensor BottConnection

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb M H
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local notation "B" => C₀(openCube 8,A)
local notation "W" => C₀(openCube 8,HilbertModule.V L)
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

def chartCLM : B →L[𝕜] C₀(Euc,A) :=
  ({toFun := BottCube.pull (BottCube.homeo 8).symm
    map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl} : B →ₗ[𝕜] C₀(Euc,A)).mkContinuous 1
    (fun a => by
      change ‖BottCube.pull (BottCube.homeo 8).symm a‖ ≤ 1 * ‖a‖
      rw [BottCube.pull_norm,one_mul])

def sectionRep : B →L[𝕜] ((N).V →L[𝕜] (N).V) :=
  (coefficientRepCLM (𝕜:=𝕜) A).comp (chartCLM X)

def creation : W →L[𝕜] ((N).V →L[𝕜] (P).V) :=
  ∑ i : Spin, ((compL 𝕜 (N).V (N).V (P).V) (spinInjectAmp X i)).comp
    ((sectionRep X).comp (sectionCoord X i))

theorem creation_apply (e : W) (z : (N).V) :
    creation X e z = ∑ i : Spin, spinInjectAmp X i (sectionRep X (sectionCoord X i e) z) := by
  simp only [creation,sum_apply,comp_apply,compL_apply]

theorem creation_weighted (f : C₀(openCube 8,𝕜)) (w : H) (a : A) (d : D) (b : A) :
    creation X (weighted f (HilbertTensor.tmul M H w a)) (HilbertTensor.tmul M D d b) =
      HilbertTensor.tmul M K (inject 𝕜 w (BottCube.pull (BottCube.homeo 8).symm f).toBCF d) (a*b) := by
  let f' := BottCube.pull (BottCube.homeo 8).symm f
  rw [creation_apply]
  have hsection (i : Spin) : chartCLM X (sectionCoord X i (weighted f (HilbertTensor.tmul M H w a))) =
      scalarCoefficientSection f' (w i • a) := by
    rw [sectionCoord_weighted]
    ext t
    rfl
  calc
    _ = ∑ i : Spin, HilbertTensor.tmul M K (w i • spinInject i (rep 𝕜 f'.toBCF d)) (a*b) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sectionRep,comp_apply,hsection,coefficientRepCLM_elementary_apply,spinInjectAmp,mixedAmp_tmul,smul_mul_assoc,map_smul,map_smul,smul_apply]
    _ = _ := by
      rw [← sum_apply,← map_sum]
      have h : ∑ k : Spin, w k • spinInject k (rep 𝕜 f'.toBCF d) = inject 𝕜 w f'.toBCF d := by
        apply PiLp.ext
        intro ⟨i,j⟩
        change (PiLp.proj (𝕜:=𝕜) 2 (fun _ : SpinPair => EucL2 𝕜) (i,j))
          (∑ k : Spin, w k • spinInject k (rep 𝕜 f'.toBCF d)) = _
        rw [map_sum]
        simp only [map_smul]
        change ∑ k : Spin, w k • spinInject k (rep 𝕜 f'.toBCF d) (i,j) = _
        simp only [spinInject_apply,rep,tensorMat_one_apply,inject_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      rw [h]

theorem creation_weighted_op (f : C₀(openCube 8,𝕜)) (w : H) (a : A) :
    creation X (weighted f (HilbertTensor.tmul M H w a)) =
      (mixedAmp D K A M (inject 𝕜 w (BottCube.pull (BottCube.homeo 8).symm f).toBCF)).comp
        (coeffAmp D A M (leftAdj A a)).val := by
  apply mixedAmp_ext D K A M
  intro d b
  rw [creation_weighted,comp_apply,coeffAmp_tmul,mixedAmp_tmul]
  rfl

theorem sectionRep_weighted (f : C₀(openCube 8,𝕜)) (a : A) (d : D) (b : A) :
    sectionRep X (weighted f a) (HilbertTensor.tmul M D d b) =
      HilbertTensor.tmul M D (rep 𝕜 (BottCube.pull (BottCube.homeo 8).symm f).toBCF d) (a*b) := by
  have h : chartCLM X (weighted f a) =
      scalarCoefficientSection (BottCube.pull (BottCube.homeo 8).symm f) a := by ext t; rfl
  rw [sectionRep,comp_apply,h,coefficientRepCLM_elementary_apply]

end Bost.KK.BottProduct

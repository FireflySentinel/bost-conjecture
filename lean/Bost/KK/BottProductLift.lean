module
public import Bost.KK.BottProductCreationCore
public import Bost.KK.BottProductDensity
public import Bost.KK.BottProductConnection
public import Bost.KK.BottOscillatorCreationField
public import Bost.KK.BottScalarActual
@[expose] public section
noncomputable section
open ContinuousLinearMap TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Bost.KK.BottProduct
open BottCycle BottDirac BottOscillator BottConnection BottClifford
open Analytic Statement Criterion.Universal Suspension BottTensor BottScalarCycle
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)
local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=A)
local notation "L" => HilbertTensor.hilb M H
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem radialSection_pull (f : C₀(openCube 8,𝕜)) (w : H) (i : Spin) :
    (BottCube.pull (BottCube.homeo 8).symm (radialSection f w i)).toBCF =
      radialSpinCoeff 𝕜 w i * (BottCube.pull (BottCube.homeo 8).symm f).toBCF := by
  ext t
  change radialSection f w i ((BottCube.homeo 8).symm t) =
    radialSpinCoeff 𝕜 w i t * f ((BottCube.homeo 8).symm t)
  rw [radialSection_apply,radialSpinCoeff_apply,mul_comm]
  congr 1
  simp only [BottRadial.cubeBounded,Homeomorph.apply_symm_apply]
  change ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin) (BottRadial.bounded 𝕜 t)) w).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM]

def liftOperator : (P).adjointable := BottScalarCycle.matrixAmp X K (radialActual 𝕜)

theorem lift_weighted (f : C₀(openCube 8,𝕜)) (w : H) (a : A)
    (η : (N).V) : (liftOperator X).val (creation X (weighted f (HilbertTensor.tmul M H w a)) η) =
      creation X ((BottCycle.operator X).val (weighted f (HilbertTensor.tmul M H w a))) η := by
  have he : (liftOperator X).val.comp (creation X (weighted f (HilbertTensor.tmul M H w a))) =
      creation X ((BottCycle.operator X).val (weighted f (HilbertTensor.tmul M H w a))) := by
    apply mixedAmp_ext D K A M
    intro d b
    rw [comp_apply,creation_weighted,liftOperator,BottScalarCycle.matrixAmp_tmul,
      operator_weighted_expansion,map_sum,sum_apply]
    let f' := (BottCube.pull (BottCube.homeo 8).symm f).toBCF
    let T : K →L[𝕜] (P).V := (HilbertTensor.tmul M K).flip (a*b)
    have h : radialActual 𝕜 (inject 𝕜 w f' d) =
        ∑ i : Spin, inject 𝕜 (EuclideanSpace.single i 1) (radialSpinCoeff 𝕜 w i*f') d := by
      have h₁ := DFunLike.congr_fun (radialActual_inject 𝕜 w f') d
      rw [comp_apply,sum_apply] at h₁
      exact h₁
    have hT := congrArg T h
    rw [map_sum] at hT
    refine hT.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [creation_weighted,radialSection_pull]
    rfl
  exact DFunLike.congr_fun he η

theorem lift_all (e : C₀(openCube 8,(L).V)) (η : (N).V) :
    (liftOperator X).val (creation X e η) = creation X ((BottCycle.operator X).val e) η := by
  let V := C₀(openCube 8,(L).V)
  let T := (N).V →L[𝕜] (P).V
  let F : V →L[𝕜] T := (ContinuousLinearMap.compL 𝕜 (N).V (P).V (P).V (liftOperator X).val).comp (creation X)
  let R : V →L[𝕜] T := (creation X).comp (BottCycle.operator X).val
  let S : Set V := Set.range fun p : C₀(openCube 8,𝕜) × H × A => weighted p.1 (HilbertTensor.tmul M H p.2.1 p.2.2)
  have hS : Dense (Submodule.span 𝕜 S : Set V) := dense_weighted_tmul X
  have hspan : Submodule.span 𝕜 S ≤ (F-R).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,w,a⟩,rfl⟩
    change F (weighted f (HilbertTensor.tmul M H w a)) - R (weighted f (HilbertTensor.tmul M H w a))=0
    apply sub_eq_zero.mpr
    apply ContinuousLinearMap.ext
    exact lift_weighted X f w a
  have he := closure_minimal hspan (F-R).isClosed_ker (hS e)
  change F e - R e = 0 at he
  exact DFunLike.congr_fun (sub_eq_zero.mp he) η

end Bost.KK.BottProduct

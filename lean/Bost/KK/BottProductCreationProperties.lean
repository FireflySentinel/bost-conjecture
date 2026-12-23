module

public import Bost.KK.BottProductCreationCore
public import Bost.KK.BottScalarCycle
public import Bost.KK.BottOscillatorCreationField
public import Bost.KK.BottDirac.SpinorUnit

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction Matrix.Norms.L2Operator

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

theorem creation_rep (e : W) (a : A) :
    (BottScalarCycle.representation X K a).comp (creation X e) =
      creation X (BottCycle.representation X a e) := by
  refine section_induction X (fun e => (BottScalarCycle.representation X K a).comp (creation X e) =
    creation X (BottCycle.representation X a e)) ?_ ?_ ?_ ?_ ?_ e
  · exact isClosed_eq (continuous_const.clm_comp (creation X).continuous)
      ((creation X).continuous.comp (BottCycle.representation X a).continuous)
  · simp
  · intro x y hx hy
    rw [map_add,map_add,map_add,comp_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,comp_smul,hx]
  · intro f w b
    have he : BottCycle.representation X a (weighted f (HilbertTensor.tmul M H w b)) =
        weighted f (HilbertTensor.tmul M H w (a*b)) := by
      ext t
      change (BottCycle.repBase X a).val (f t • HilbertTensor.tmul M H w b) = f t • HilbertTensor.tmul M H w (a*b)
      rw [map_smul,BottCycle.repBase_tmul]
    rw [he]
    apply mixedAmp_ext D K A M
    intro d n
    rw [comp_apply,creation_weighted,creation_weighted]
    change (BottScalarCycle.repBase X K a).val (HilbertTensor.tmul M K _ (b*n)) = _
    rw [BottScalarCycle.repBase_tmul,mul_assoc]

theorem creation_grade (e : W) :
    (BottScalarCycle.matrixAmp X K (actualGrading 𝕜)).val.comp (creation X e) =
      (creation X ((BottCycle.grading X).val e)).comp
        (BottScalarCycle.matrixAmp X D (gamma 𝕜)).val := by
  refine section_induction X (fun e => (BottScalarCycle.matrixAmp X K (actualGrading 𝕜)).val.comp (creation X e) =
      (creation X ((BottCycle.grading X).val e)).comp
        (BottScalarCycle.matrixAmp X D (gamma 𝕜)).val) ?_ ?_ ?_ ?_ ?_ e
  · exact isClosed_eq (continuous_const.clm_comp (creation X).continuous)
      (((creation X).continuous.comp (BottCycle.grading X).val.continuous).clm_comp continuous_const)
  · simp
  · intro x y hx hy
    rw [map_add,map_add,map_add,comp_add,add_comp,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,comp_smul,smul_comp,hx]
  · intro f w a
    have he : (BottCycle.grading X).val (weighted f (HilbertTensor.tmul M H w a)) =
        weighted f (HilbertTensor.tmul M H (Matrix.toEuclideanCLM (n:=Spin) (𝕜:=𝕜) (BottMatrix.parity 𝕜) w) a) := by
      ext t
      change (BottCycle.matrixAmp X (BottMatrix.parity 𝕜)).val (f t • HilbertTensor.tmul M H w a) = _
      rw [map_smul,BottCycle.matrixAmp_tmul]
      rfl
    rw [he]
    apply mixedAmp_ext D K A M
    intro d b
    rw [comp_apply,comp_apply,creation_weighted,BottScalarCycle.matrixAmp_tmul,
      BottScalarCycle.matrixAmp_tmul,creation_weighted,actualGrading_inject]

theorem creation_act [SeparableSpace K] (u : D) (hu : ‖u‖=1) (v : K) (hv : ‖v‖=1)
    (g : G) (e : W) :
    ((BottScalarCycle.tensorModule X K v hv).act g).toLinearIsometry.toContinuousLinearMap.comp (creation X e) =
      (creation X ((BottCycle.moduleE X).act g e)).comp
        (((BottScalarCycle.tensorModule X D u hu).act g).toLinearIsometry.toContinuousLinearMap) := by
  refine section_induction X (fun e =>
    ((BottScalarCycle.tensorModule X K v hv).act g).toLinearIsometry.toContinuousLinearMap.comp (creation X e) =
      (creation X ((BottCycle.moduleE X).act g e)).comp
        (((BottScalarCycle.tensorModule X D u hu).act g).toLinearIsometry.toContinuousLinearMap)) ?_ ?_ ?_ ?_ ?_ e
  · exact isClosed_eq (continuous_const.clm_comp (creation X).continuous)
      (((creation X).continuous.comp ((BottCycle.moduleE X).act g).continuous).clm_comp continuous_const)
  · simp
  · intro x y hx hy
    rw [map_add,map_add,map_add,comp_add,add_comp,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,comp_smul,smul_comp,hx]
  · intro f w a
    have he : (BottCycle.moduleE X).act g (weighted f (HilbertTensor.tmul M H w a)) =
        weighted f (HilbertTensor.tmul M H w (X.alg.action g a)) := by
      ext t
      change (BottCycle.tensorModule X).act g (f t • HilbertTensor.tmul M H w a) = _
      rw [map_smul,BottCycle.tensor_act_tmul]
      rfl
    rw [he]
    apply mixedAmp_ext D K A M
    intro d b
    rw [comp_apply,comp_apply,creation_weighted]
    change (BottScalarCycle.tensorModule X K v hv).act g (HilbertTensor.tmul M K _ (a*b)) =
      creation X (weighted f (HilbertTensor.tmul M H w (X.alg.action g a)))
        ((BottScalarCycle.tensorModule X D u hu).act g (HilbertTensor.tmul M D d b))
    rw [BottScalarCycle.tensor_act_tmul,BottScalarCycle.tensor_act_tmul,creation_weighted,map_mul]

end Bost.KK.BottProduct

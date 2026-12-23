module
public import Bost.KK.BottProductLift
public import Bost.KK.BottDirac.CoefficientCycleBase
public import Bost.KK.BottWeakConnection
@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Bost.KK.BottProduct
open BottDirac BottOscillator BottConnection BottClifford
open Analytic Statement Criterion.Universal Suspension BottTensor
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
set_option backward.isDefEq.respectTransparency false

theorem connection_weighted_raw (f : C₀(openCube 8,𝕜)) (w : H) (a : A) :
    (creation X (weighted f (HilbertTensor.tmul M H w a))).comp (diracOperator X).val -
      (BottScalarCycle.matrixAmp X K (actualTransform 𝕜)).val.comp
        (creation X ((BottCycle.grading X).val (weighted f (HilbertTensor.tmul M H w a)))) ∈
      (N).mixedCompactOperators (P) := by
  rw [BottCycle.grading_weighted_expansion,creation_weighted_op,creation_weighted_op]
  apply mixedAmp_connection A D K M
  · exact inject_connection_compact 𝕜 w _ (c0_vanishes (BottCube.pull (BottCube.homeo 8).symm f))
  · exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

end Bost.KK.BottProduct

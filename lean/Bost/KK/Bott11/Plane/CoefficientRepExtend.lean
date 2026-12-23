module

public import Bost.KK.Bott11.Plane.CoefficientRepRaw
public import Bost.KK.BottDirac.CoefficientExtension

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TensorProduct
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.KK.Bott11.Plane
open Bost.KK.BottDirac (DenseLinearExtensionData denseLinearExtensionData)
open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal BottTensor
open L2GeneralTensor L2Module

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] (B : Type*)
 [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
 [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
 [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "H" => HS 𝕜
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "P" => HilbertTensor.pre M H
local notation "Q" => l2Pre M (volume : Measure Euc)
local notation "L" => HilbertTensor.hilb M H
local notation "SA" => C₀(Euc,𝕜)
local notation "W" => C₀(Euc,B)

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem coefficientTensor_dense :
    DenseRange (c0CoefficientTensor (𝕜:=𝕜) (X:=Euc) (V:=B)) := by
  let _ : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  let _ : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : NormedSpace ℝ 𝕜 := RCLike.toInnerProductSpaceReal.toNormedSpace
  exact denseRange_c0CoefficientTensor


attribute [local irreducible] completedMultiplier c0CoefficientTensor

def coefficientRepData : DenseLinearExtensionData (K:=𝕜) (E:=SA ⊗[𝕜] B) (A:=W) (D:=((L).V →L[𝕜] (L).V))
    (c0CoefficientTensor (𝕜:=𝕜) (X:=Euc) (V:=B)) (completedMultiplierLinear (𝕜:=𝕜) B) :=
  denseLinearExtensionData (K:=𝕜) (E:=SA ⊗[𝕜] B) (A:=W) (D:=((L).V →L[𝕜] (L).V))
    (c0CoefficientTensor (𝕜:=𝕜) (X:=Euc) (V:=B)) (completedMultiplierLinear (𝕜:=𝕜) B)
    (coefficientTensor_dense (𝕜:=𝕜) B) (fun z => completedMultiplier_norm (𝕜:=𝕜) B z)

def coefficientRepCLM : W →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  (coefficientRepData (𝕜:=𝕜) B).map

theorem coefficientRepCLM_tensor (z : SA ⊗[𝕜] B) :
    coefficientRepCLM (𝕜:=𝕜) B (c0CoefficientTensor z) = completedMultiplier B z :=
  (coefficientRepData (𝕜:=𝕜) B).agrees z

theorem coefficientRepCLM_norm (f : W) : ‖coefficientRepCLM (𝕜:=𝕜) B f‖ ≤ ‖f‖ :=
  (coefficientRepData (𝕜:=𝕜) B).bounded f

end Bost.KK.Bott11.Plane

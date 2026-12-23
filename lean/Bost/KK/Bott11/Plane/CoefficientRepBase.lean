module

public import Bost.KK.Bott11.Plane.CoefficientRepExtend

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TensorProduct
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.KK.Bott11.Plane
open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal BottTensor
open L2GeneralTensor L2Module

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] (B : Type*)
 [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
 [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
 [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "H" => HS 𝕜
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "P" => HilbertTensor.pre M H
local notation "Q" => l2Pre M (volume : Measure Euc)
local notation "L" => HilbertTensor.hilb M H
local notation "A" => C₀(Euc,𝕜)
local notation "W" => C₀(Euc,B)

theorem coefficientRepCLM_elementary_apply (f : A) (b : B) (v : H) (a : B) :
    coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection f b) (HilbertTensor.tmul M H v a) =
      HilbertTensor.tmul M H (rep 𝕜 f.toBCF v) (b*a) := by
  have he := coefficientRepCLM_tensor (𝕜:=𝕜) B (f ⊗ₜ b)
  rw [c0CoefficientTensor_tmul] at he
  rw [he]
  exact (completedMultiplier_embed B (f ⊗ₜ b) (v ⊗ₜ a)).trans
    (congrArg (P).embed (rawMultiplier_tmul B f b v a))

theorem coefficientRepCLM_elementary (f : A) (b : B) :
    coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection f b) =
      (scalarAmpCLM' H B M (rep 𝕜 f.toBCF)).val *
      (coeffAmp H B M (leftAdj B b)).val := by
  apply HilbertTensor.ext_tmul M H
  intro v a
  rw [coefficientRepCLM_elementary_apply]
  change _ = (scalarAmpCLM' H B M (rep 𝕜 f.toBCF)).val
      ((coeffAmp H B M (leftAdj B b)).val (HilbertTensor.tmul M H v a))
  rw [coeffAmp_tmul,scalarAmpCLM'_tmul]
  rfl

end Bost.KK.Bott11.Plane

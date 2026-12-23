module

public import Bost.KK.BottTensorCovariant

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.BottTensor

open Analytic Statement Criterion.Universal

variable {𝕜 : Type} [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [Fact (IsCStar 𝕜 A)]
  {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := B)
local notation "K" => HilbertTensor.hilb N H

omit [CompleteSpace H] in
theorem coeffMap_weighted_right (f : A →⋆ₙₐ[𝕜] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)
    (v : H) (a : A) (b : B) (r s : 𝕜) :
    (K).right (s • b) (coeffMap H f hf (r • HilbertTensor.tmul M H v a)) =
      (r*s) • HilbertTensor.tmul N H v (f a * b) := by
  rw [map_smul (coeffMap H f hf), coeffMap_tmul]
  rw [map_smul (K).right, smul_apply, map_smul]
  rw [HilbertTensor.right_tmul_eq, smul_smul, mul_comm s r]
  rfl

end Bost.KK.BottTensor

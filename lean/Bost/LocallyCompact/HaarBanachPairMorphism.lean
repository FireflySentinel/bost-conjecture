module

public import Bost.LocallyCompact.HaarBanachPair
public import Bost.LocallyCompact.HaarWeightedFunctoriality

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.Analytic.BanachPair

variable {𝕜 B C : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C]

structure MapOver (f : B →ₙₐ[𝕜] C) (E : BanachPair 𝕜 B) (F : BanachPair 𝕜 C) where
  left : E.Left →L[𝕜] F.Left
  right : E.Right →L[𝕜] F.Right
  left_action (b : B) (x : E.Left) : left (E.left b x) = F.left (f b) (left x)
  right_action (b : B) (x : E.Right) : right (E.right b x) = F.right (f b) (right x)
  pairing (x : E.Left) (y : E.Right) : f (E.pairing x y) = F.pairing (left x) (right y)

namespace MapOver

variable {f : B →ₙₐ[𝕜] C} {E : BanachPair 𝕜 B} {F : BanachPair 𝕜 C} (h : MapOver f E F)

theorem rankOne_left (x : E.Right) (y z : E.Left) :
    h.left ((E.rankOne x y).1 z) = (F.rankOne (h.right x) (h.left y)).1 (h.left z) := by
  rw [E.rankOne_left, F.rankOne_left, h.left_action, h.pairing]

theorem rankOne_right (x : E.Right) (y : E.Left) (z : E.Right) :
    h.right ((E.rankOne x y).2 z) = (F.rankOne (h.right x) (h.left y)).2 (h.right z) := by
  rw [E.rankOne_right, F.rankOne_right, h.right_action, h.pairing]

end MapOver

end Bost.Analytic.BanachPair

namespace Bost.LocallyCompact
namespace HaarBanachPair

open Bost.Analytic.BanachPair WeightedHaarCrossedProduct

variable {𝕜 G B C : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [NormedSpace ℝ C] [CompleteSpace C]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [IsScalarTower ℝ 𝕜 C]
    [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
    {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} [β.StronglyContinuous] [γ.StronglyContinuous]
    {E : BanachPair 𝕜 B} {F : BanachPair 𝕜 C}
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]
    [NormedSpace ℝ F.Left] [IsScalarTower ℝ 𝕜 F.Left] [NormedSpace ℝ F.Right] [IsScalarTower ℝ 𝕜 F.Right]
    {f : B →ₙₐ[𝕜] C} (h : MapOver f E F) (hf : Continuous f) (he : ∀ g b, f (β g b) = γ g (f b))
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)

def descendMapOver :
    MapOver (mapCoefficients (μ := μ) (L := L) f hf he)
      (haarDescendedBanachPair β μ L E) (haarDescendedBanachPair γ μ L F) where
  left := h.left.compLpL 1 μ
  right := h.right.compLpL 1 μ
  left_action b x := by
    change h.left.compLpL 1 μ ((haarLeftKernel β E).convolution μ L b x) =
      (haarLeftKernel γ F).convolution μ L (mapCoefficients f hf he b) (h.left.compLpL 1 μ x)
    rw [mapCoefficients_eq_compLpL]
    apply (haarLeftKernel β E).convolution_map μ L (haarLeftKernel γ F)
    intro g k b x
    change h.left (E.left (β (g * k)⁻¹ b) x) = F.left (γ (g * k)⁻¹ (f b)) (h.left x)
    rw [h.left_action, he]
  right_action b x := by
    change h.right.compLpL 1 μ ((haarRightKernel β E).convolution μ L x b) =
      (haarRightKernel γ F).convolution μ L (h.right.compLpL 1 μ x) (mapCoefficients f hf he b)
    rw [mapCoefficients_eq_compLpL]
    apply (haarRightKernel β E).convolution_map μ L (haarRightKernel γ F)
    intro g k x b
    change h.right (E.right (β g b) x) = F.right (γ g (f b)) (h.right x)
    rw [h.right_action, he]
  pairing x y := by
    change (coefficientLinearMap f hf).compLpL 1 μ ((haarPairKernel β E).convolution μ L x y) =
      (haarPairKernel γ F).convolution μ L (h.left.compLpL 1 μ x) (h.right.compLpL 1 μ y)
    apply (haarPairKernel β E).convolution_map μ L (haarPairKernel γ F)
    intro g k x y
    change f (β g (E.pairing x y)) = γ g (F.pairing (h.left x) (h.right y))
    rw [he, h.pairing]

end HaarBanachPair
end Bost.LocallyCompact

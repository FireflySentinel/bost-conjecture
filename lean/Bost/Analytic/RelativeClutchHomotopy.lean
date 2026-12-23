module

public import Bost.Analytic.KHomotopy
public import Bost.Analytic.RelativeClutchIndex

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Spec Bost.TopK

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {A D : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing D] [NormedAlgebra 𝕜 D]
    {J : Ideal A} {K : Ideal D}
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Source" => idealAlgebra (𝕜 := 𝕜) J
local notation "Target" => idealAlgebra (𝕜 := 𝕜) K

theorem NormalizedIdealProjection.kZeroClass_eq_of_algHomotopy
    (p : NormalizedIdealProjection J (base ι 𝕜))
    (p₀ p₁ : NormalizedIdealProjection K (base ι 𝕜)) (f : I → Source →ₙₐ[𝕜] Target)
    (hf : Continuous fun z : I × Source => f z.1 z.2)
    (h₀ : onProj (unitizedComparisonContinuous (f 0) (hf.comp (continuous_const.prodMk continuous_id)))
      p.toBanachProjection = p₀.toBanachProjection)
    (h₁ : onProj (unitizedComparisonContinuous (f 1) (hf.comp (continuous_const.prodMk continuous_id)))
      p.toBanachProjection = p₁.toBanachProjection) : p₀.kZeroClass = p₁.kZeroClass := by
  have h₀' := p.kZeroClass_map p₀ (f 0) (hf.comp (continuous_const.prodMk continuous_id)) h₀
  have h₁' := p.kZeroClass_map p₁ (f 1) (hf.comp (continuous_const.prodMk continuous_id)) h₁
  exact h₀'.symm.trans ((DFunLike.congr_fun (nonUnitalK_map_eq_of_algHomotopy f hf 0) p.kZeroClass).trans h₁')

end Bost.Analytic

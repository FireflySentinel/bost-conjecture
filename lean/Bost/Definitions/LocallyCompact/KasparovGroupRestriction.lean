module

public import Definitions.Analytic.KasparovHomotopy
public import Definitions.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

open scoped unitInterval

namespace Bost

namespace Analytic

variable {𝕜 H : Type*} [RCLike 𝕜] [Group H] [TopologicalSpace H]

variable {A₀ B₀ : Type*} [NonUnitalNormedRing A₀] [NormedSpace 𝕜 A₀] [StarRing A₀] [CStarRing A₀]
  [NonUnitalNormedRing B₀] [NormedSpace 𝕜 B₀] [StarRing B₀] [CStarRing B₀] [StarModule 𝕜 B₀]
  {α₀ : IsometricAction 𝕜 H A₀} {β₀ : IsometricAction 𝕜 H B₀}

structure ContinuousKasparovHomotopy (c d : ContinuousKasparovCycle α₀ β₀) where
  pathCycle : ContinuousKasparovCycle α₀ (sectionAction (J := I) β₀)
  start : KasparovFiberEvaluation pathCycle.toKasparovCycle 0 c.toKasparovCycle
  finish : KasparovFiberEvaluation pathCycle.toKasparovCycle 1 d.toKasparovCycle

end Analytic

end Bost

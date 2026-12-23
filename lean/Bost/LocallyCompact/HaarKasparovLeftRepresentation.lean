module

public import Bost.LocallyCompact.HaarRegularSupportedCoefficientMap
public import Bost.LocallyCompact.HaarKasparovLinkingCoefficients

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : KasparovCycle α β) [c.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "p" => c.E.linkingFirstMultiplier


theorem haarLeftLinkingCoefficient_compress (a : A) :
    (p) * c.haarLeftLinkingCoefficient a * (p) = c.haarLeftLinkingCoefficient a := by
  have h := c.haarLeftLinkingCoefficient_first (star a)
  have hr : c.haarLeftLinkingCoefficient a * (p) = c.haarLeftLinkingCoefficient a := by
    simpa only [star_mul,map_star,star_star,(E).linkingFirstMultiplier_star.star_eq] using
      congrArg (fun t : Y => star t) h
  rw [c.haarLeftLinkingCoefficient_first,hr]

def haarDescendedLeftCoefficientMap :=
  reducedRegularCoefficientCornerMap (α := α) (β := λ₁) μ c.haarLeftLinkingCoefficient
    c.haarLeftLinkingCoefficient_equivariant (faithfulCoefficientRepresentation Y) (p)
    (E).linkingFirstMultiplier_sq (E).linkingFirstMultiplier_star (E).linkingFirstMultiplier_fixed
    c.haarLeftLinkingCoefficient_compress

end Bost.Analytic.KasparovCycle

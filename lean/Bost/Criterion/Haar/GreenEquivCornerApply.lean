module

public import Bost.Criterion.Haar.GreenCornerEquiv
public import Bost.Criterion.Haar.GreenInducedEquiv

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance cornerApplyCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance cornerApplyLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous] [SeparableSpace D] [SeparableSpace (Induced L β)]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem baseCornerK_eq_kmap {H : Type (max u v)} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x) :
    baseCornerK.{u, v} μ L ν β σ x = nonUnitalKComparisonMap
      (baseSubHom.{u, v} μ L ν β σ).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (baseSubHom.{u, v} μ L ν β σ)) 0 x := by
  simp only [baseCornerK, baseCornerColumns, baseCornerStage]
  rfl

theorem inducedCornerK_eq_kmap {H : Type (max u v)} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x) :
    inducedCornerK.{u, v} μ L ν β σ x = nonUnitalKComparisonMap
      (inducedSubHom.{u, v} μ L ν β σ).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (inducedSubHom.{u, v} μ L ν β σ)) 0 x := by
  simp only [inducedCornerK, inducedCornerColumns, inducedCornerStage]
  rfl

end Bost.Criterion.Haar.Green

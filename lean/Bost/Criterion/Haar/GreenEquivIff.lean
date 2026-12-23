module

public import Bost.Criterion.Haar.GreenEquivEmbedding
public import Bost.Criterion.Haar.GreenEquivCompositeIff
public import Bost.Criterion.Haar.GreenEquivCornerApply

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance greenIffCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenIffLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous] [SeparableSpace D] [SeparableSpace (Induced L β)]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

local notation "π" => faithfulCoefficientRepresentation D

theorem greenKOf_eq_iff (x y) :
    greenKOf.{u, v} μ L ν β x = y ↔
      (letI := closedSubalgebraCStar (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π)
       letI := closedSubalgebraCStar (universalSubalgebra μ (inducedAction L β))
         (isClosed_universalSubalgebra μ (inducedAction L β))
       nonUnitalKComparisonMap ((baseSubHom.{u, v} μ L ν β π).comp
             (toClosedSubHom (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π))).toNonUnitalAlgHom
           (continuous_nonUnitalCStarHom _) 0 x =
         nonUnitalKComparisonMap ((inducedSubHom.{u, v} μ L ν β π).comp
             ((inducedModel.{u, v} μ L β).comp (toClosedSubHom
               (universalSubalgebra μ (inducedAction L β))
               (isClosed_universalSubalgebra μ (inducedAction L β))))).toNonUnitalAlgHom
           (continuous_nonUnitalCStarHom _) 0 y) :=
  compositeK_eq_iff.{max u v} (baseCornerK.{u, v} μ L ν β π) (inducedCornerK.{u, v} μ L ν β π)
    (inducedModel.{u, v} μ L β) (inducedModel_bijective.{u, v} μ L β) (baseSubHom.{u, v} μ L ν β π)
    (inducedSubHom.{u, v} μ L ν β π) (baseCornerK_eq_kmap.{u, v} μ L ν β π)
    (inducedCornerK_eq_kmap.{u, v} μ L ν β π) x y

end Bost.Criterion.Haar.Green

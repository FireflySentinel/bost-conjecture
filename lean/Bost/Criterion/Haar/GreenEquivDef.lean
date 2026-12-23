module

public import Bost.Criterion.Haar.GreenEquivEmbedding

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance greenCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable (B : Obj.{max u v} ℂ L)

local instance objectSeparable : SeparableSpace B.alg.carrier := B.admissible.2.2

local instance objectInducedSeparable : SeparableSpace (Induced L B.alg.action) :=
  (B.ind L).admissible.2.2

omit hL in
theorem inducedEmbedding_val (g : HaarCrossedProduct (inducedAction L B.alg.action) μ) :
    (inducedEmbedding.{u, v} μ L ν B
        (universalRegularHaarComparison (inducedAction L B.alg.action) μ g)).val =
      inducedBlock μ L ν (inducedIntegrated μ L B.alg.action
        (faithfulCoefficientRepresentation B.alg.carrier) g) :=
  inducedEmbeddingOf_val.{u, v} μ L ν B.alg.action g

end Bost.Criterion.Haar.Green

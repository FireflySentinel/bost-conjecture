module

public import Bost.Criterion.Haar.GreenCornerK
public import Bost.Criterion.Haar.GreenBaseModel
public import Bost.Criterion.Haar.GreenModel

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance embeddingCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance embeddingLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

section Abstract

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]

local notation "π" => faithfulCoefficientRepresentation D

def baseEmbeddingOf : UniversalReducedHaarCrossedProduct β ν →⋆ₙₐ[ℂ] LinkingSub.{u, v} μ L ν β π :=
  (baseSubHom.{u, v} μ L ν β π).comp (baseModel.{u, v} L ν β)

def inducedEmbeddingOf : UniversalReducedHaarCrossedProduct (inducedAction L β) μ →⋆ₙₐ[ℂ]
    LinkingSub.{u, v} μ L ν β π :=
  (inducedSubHom.{u, v} μ L ν β π).comp
    ((inducedModel.{u, v} μ L β).comp (universalSubHom.{max u v, v} μ (inducedAction L β)))

omit hL in
theorem inducedEmbeddingOf_val (g : HaarCrossedProduct (inducedAction L β) μ) :
    (inducedEmbeddingOf.{u, v} μ L ν β (universalRegularHaarComparison (inducedAction L β) μ g)).val =
      inducedBlock μ L ν (inducedIntegrated μ L β π g) := by
  have h₁ : universalSubHom μ (inducedAction L β)
      (universalRegularHaarComparison (inducedAction L β) μ g) =
        universalComparisonInduced.{u, v} μ L β g :=
    universalSubHom_comparison μ (inducedAction L β) g
  have h₂ := (congrArg (inducedModel.{u, v} μ L β) h₁).trans (inducedModel_apply.{u, v} μ L β g)
  exact congrArg (fun t => (inducedSubHom μ L ν β π t).val) h₂

end Abstract

end Bost.Criterion.Haar.Green

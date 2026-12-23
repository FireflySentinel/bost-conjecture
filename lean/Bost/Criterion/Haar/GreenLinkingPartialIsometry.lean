module

public import Bost.Criterion.Haar.GreenEquivEmbedding
public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v w

local instance linkingPartialCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

section LinkingVector

variable {E F : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (y : E →L[ℂ] F)

local notation "W" =>
  ContinuousLinearMap.comp (rightInclusion E F) (ContinuousLinearMap.comp y (leftProjection E F))

theorem linkingVector_adjoint :
    adjoint W = (leftInclusion E F).comp ((adjoint y).comp (rightProjection E F)) := by
  rw [adjoint_comp, adjoint_comp, adjoint_leftProjection, adjoint_rightInclusion,
    ContinuousLinearMap.comp_assoc]

omit [CompleteSpace E] [CompleteSpace F] in
theorem linkingVector_comp_self : (W).comp (W) = 0 := by
  refine ContinuousLinearMap.ext fun t => ?_
  change rightInclusion E F (y (leftProjection E F (rightInclusion E F
    (y (leftProjection E F t))))) = 0
  have h (s : F) : leftProjection E F (rightInclusion E F s) = 0 := rfl
  rw [h, map_zero, map_zero]

theorem linkingVector_adjoint_comp (q : E →L[ℂ] E) (h : (adjoint y).comp y = q) :
    (adjoint (W)).comp (W) = (leftInclusion E F).comp (q.comp (leftProjection E F)) := by
  rw [linkingVector_adjoint, ← h]
  refine ContinuousLinearMap.ext fun t => ?_
  rfl

theorem linkingVector_comp_adjoint (g : F →L[ℂ] F) (h : y.comp (adjoint y) = g) :
    (W).comp (adjoint (W)) = (rightInclusion E F).comp (g.comp (rightProjection E F)) := by
  rw [linkingVector_adjoint, ← h]
  refine ContinuousLinearMap.ext fun t => ?_
  rfl

end LinkingVector

theorem exists_linking_partialIsometry {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous]
    (q : UniversalReducedHaarCrossedProduct β ν)
    (g : HaarCrossedProduct (inducedAction L β) μ)
    (y : Lp (faithfulCoefficientHilbert D).Carrier 2 ν →L[ℂ]
      Lp (faithfulCoefficientHilbert D).Carrier 2 μ)
    (hy : y ∈ vectorSpace μ L ν β (faithfulCoefficientRepresentation D))
    (hsource : (adjoint y).comp y = q.val)
    (hrange : y.comp (adjoint y) =
      inducedIntegrated μ L β (faithfulCoefficientRepresentation D) g) :
    ∃ w : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D), w * w = 0 ∧
      star w * w = baseEmbeddingOf.{u, v} μ L ν β q ∧
      w * star w = inducedEmbeddingOf.{u, v} μ L ν β
        (universalRegularHaarComparison (inducedAction L β) μ g) := by
  let z := vectorElement μ L ν β (faithfulCoefficientRepresentation D) ⟨y, hy⟩
  let w : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D) :=
    ClosedSub.mk z.val z.property
  refine ⟨w, ClosedSub.ext (linkingVector_comp_self y),
    ClosedSub.ext (linkingVector_adjoint_comp y q.val hsource), ClosedSub.ext ?_⟩
  rw [inducedEmbeddingOf_val.{u, v} μ L ν β g]
  exact linkingVector_comp_adjoint y _ hrange

end Bost.Criterion.Haar.Green

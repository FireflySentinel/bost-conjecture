module

public import Bost.Criterion.Haar.GreenCornerK

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance modelBCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance modelBLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]

local notation "π" => faithfulCoefficientRepresentation D

def baseModel : UniversalReducedHaarCrossedProduct β ν →⋆ₙₐ[ℂ] BaseSub L ν β π where
  toFun x := ClosedSub.mk x.val x.property
  map_smul' _ _ := ClosedSub.ext rfl
  map_zero' := ClosedSub.ext rfl
  map_add' _ _ := ClosedSub.ext rfl
  map_mul' _ _ := ClosedSub.ext rfl
  map_star' _ := ClosedSub.ext rfl

omit [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem baseModel_bijective : Bijective (baseModel L ν β) :=
  ⟨fun _ _ h => Subtype.ext (congrArg ClosedSub.val h),
    fun y => ⟨⟨y.val, y.mem⟩, ClosedSub.ext rfl⟩⟩

end Bost.Criterion.Haar.Green

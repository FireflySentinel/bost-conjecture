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

local instance cornerECountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance cornerELocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H : Type (max u v)} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "J₁" => leftInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "J₂" => rightInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "P₁" => leftProjection (Lp H 2 ν) (Lp H 2 μ)
local notation "P₂" => rightProjection (Lp H 2 ν) (Lp H 2 μ)

variable [SeparableSpace D] [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)]
  [NeZero (BottData.c ℂ)]

def baseCornerStage :=
  have : SeparableSpace (linkingAlgebra μ L ν β π) := separableSpace_linking μ L ν β π
  have : SeparableSpace (baseAlgebra L ν β π) := (isSeparable_baseAlgebra L ν β π).separableSpace
  subalgebraKEquiv (K := LinkingSpace μ L ν (H := H)) (K' := Lp H 2 ν)
    (linkingAlgebra μ L ν β π) (isClosed_linkingAlgebra μ L ν β π)
    (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π)
    (baseProjectionOperator μ L ν (H := H)) (baseProjection_sq μ L ν) (baseProjection_star μ L ν)
    (baseProjection_mul_mem μ L ν β π) (mul_baseProjection_mem μ L ν β π) (baseBlock μ L ν)
    (base_block_mem μ L ν β π)
    (baseBlock_add μ L ν) (baseBlock_smul μ L ν) (baseBlock_mul μ L ν) (baseBlock_star μ L ν)
    (baseBlock_injective μ L ν) (baseCorner_range μ L ν β π)

end Bost.Criterion.Haar.Green

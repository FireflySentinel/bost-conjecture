module

public import Bost.Criterion.Haar.GreenCornerK
public import Bost.Criterion.Haar.GreenReducedNorm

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

local instance modelHCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance modelHLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]

local notation "π" => faithfulCoefficientRepresentation D

def inducedComparisonModel :
    HaarCrossedProduct (inducedAction L β) μ →⋆ₙₐ[ℂ] InducedSub μ L β π where
  toFun x := ClosedSub.mk (inducedIntegrated μ L β π x) (inducedIntegrated_mem μ L β π x)
  map_smul' r x := ClosedSub.ext (map_smul (inducedIntegrated μ L β π) r x)
  map_zero' := ClosedSub.ext (map_zero (inducedIntegrated μ L β π))
  map_add' x y := ClosedSub.ext (map_add (inducedIntegrated μ L β π) x y)
  map_mul' x y := ClosedSub.ext (map_mul (inducedIntegrated μ L β π) x y)
  map_star' x := ClosedSub.ext
    ((inducedCovariant μ L β π).integratedHaarAlgHom_star μ
      (haarRegularCovariant_star_group (inducedAction L β) μ
        (pointRepresentation L β π 1).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1)))
      (haarRegularCovariant_star_representation (inducedAction L β) μ
        (pointRepresentation L β π 1).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1))
        (map_star (pointRepresentation L β π 1))) x)

omit [β.StronglyContinuous] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem denseRange_inducedComparisonModel :
    DenseRange (inducedComparisonModel μ L β) := by
  intro x
  rw [ClosedSub.isInducing_val.closure_eq_preimage_closure_image]
  have h : ClosedSub.val '' range (inducedComparisonModel μ L β) =
      range (inducedIntegrated μ L β π) := by
    rw [← range_comp]
    rfl
  change x.val ∈ closure (ClosedSub.val '' range (inducedComparisonModel μ L β))
  rw [h]
  exact x.mem

omit [β.StronglyContinuous] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem inducedComparisonModel_mem_closure (x : InducedSub μ L β π) :
    x.val ∈ closure (range fun a => (inducedComparisonModel μ L β a).val) :=
  x.mem

end Bost.Criterion.Haar.Green

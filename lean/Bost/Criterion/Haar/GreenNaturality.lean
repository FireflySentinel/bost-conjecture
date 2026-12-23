module

public import Bost.Criterion.Haar.GreenNaturalityBase
public import Bost.Criterion.Haar.GreenTransferHom

@[expose] public noncomputable section

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

local instance naturalTransferCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance naturalTransferCoefficientOrder.{w} {D : Type w} [NonUnitalCStarAlgebra D] :
    PartialOrder D :=
  CStarAlgebra.spectralOrder _

local instance naturalTransferCoefficientStarOrder.{w} {D : Type w}
    [NonUnitalCStarAlgebra D] : StarOrderedRing D :=
  CStarAlgebra.spectralOrderedRing _

local instance naturalTransferInducedOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : PartialOrder (Induced L β) :=
  CStarAlgebra.spectralOrder _

local instance naturalTransferInducedStarOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : StarOrderedRing (Induced L β) :=
  CStarAlgebra.spectralOrderedRing _

theorem exists_linkingSubTransfer {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B') :
    ∃ ψ : LinkingSub.{u, v} μ L ν B.alg.action
          (faithfulCoefficientRepresentation B.alg.carrier) →⋆ₙₐ[ℂ]
        LinkingSub.{u, v} μ L ν B'.alg.action
          (faithfulCoefficientRepresentation B'.alg.carrier),
      (∀ x, ψ (baseEmbeddingOf.{u, v} μ L ν B.alg.action x) =
        baseEmbeddingOf.{u, v} μ L ν B'.alg.action
          (universalReducedHaarMap ν f.toHom f.equivariant x)) ∧
      ∀ y, ψ (inducedEmbeddingOf.{u, v} μ L ν B.alg.action y) =
        inducedEmbeddingOf.{u, v} μ L ν B'.alg.action
          (universalReducedHaarMap μ
            (ClosedInduction.mapHom L f.toHom f.norm_le f.equivariant)
            (fun _ _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))) y) := by
  exact (exists_linkingTransfer.{u, v} μ L ν f).imp fun ψ h =>
    ⟨fun x => baseEmbeddingOf_square.{u, v} μ L ν B.alg.action B'.alg.action ψ f.toHom
      f.equivariant h.1 x,
    fun y => inducedEmbeddingOf_square.{u, v} μ L ν B.alg.action B'.alg.action ψ
      (ClosedInduction.mapHom L f.toHom f.norm_le f.equivariant)
      (fun _ _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      h.2 y⟩

end Bost.Criterion.Haar.Green

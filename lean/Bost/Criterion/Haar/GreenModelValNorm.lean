module

public import Bost.Criterion.Haar.GreenModelNorm
public import Bost.Criterion.Haar.GreenUniversalSub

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
  (L : Subgroup G)

local instance valNormCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]

local notation "π" => faithfulCoefficientRepresentation D

def universalComparisonInduced :
    HaarCrossedProduct (inducedAction L β) μ →⋆ₙₐ[ℂ]
      UniversalSub.{max u v, v} μ (inducedAction L β) :=
  universalComparisonSub.{max u v, v} μ (inducedAction L β)

theorem universalComparisonInduced_mem_closure
    (x : UniversalSub.{max u v, v} μ (inducedAction L β)) :
    x.val ∈ closure (range fun a => (universalComparisonInduced.{u, v} μ L β a).val) :=
  x.mem

theorem norm_val_inducedComparisonModel (f : HaarCrossedProduct (inducedAction L β) μ) :
    ‖(inducedComparisonModel.{u, v} μ L β f).val‖ =
      ‖(universalComparisonInduced.{u, v} μ L β f).val‖ :=
  norm_inducedComparisonModel.{u, v} μ L β f

end Bost.Criterion.Haar.Green

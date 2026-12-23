module

public import Bost.Criterion.Haar.GreenModelValNorm
public import Bost.Criterion.Haar.GreenDenseHom

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

section Abstract

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] {C C' : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra C']
  {S : NonUnitalStarSubalgebra ℂ C} {hS : IsClosed (S : Set C)} {S' : NonUnitalStarSubalgebra ℂ C'}
  {hS' : IsClosed (S' : Set C')} (e : E →⋆ₙₐ[ℂ] ClosedSub S hS) (f : E →⋆ₙₐ[ℂ] ClosedSub S' hS')
  (he : ∀ x : ClosedSub S hS, x.val ∈ closure (Set.range fun a => (e a).val))
  (hf : ∀ x : ClosedSub S' hS', x.val ∈ closure (Set.range fun a => (f a).val))
  (hn : ∀ x, ‖(f x).val‖ = ‖(e x).val‖)

def closedSubExtension : ClosedSub S hS →⋆ₙₐ[ℂ] ClosedSub S' hS' :=
  (exists_bijective_closedSubHom e f he hf hn).choose

theorem closedSubExtension_bijective : Bijective (closedSubExtension e f he hf hn) :=
  (exists_bijective_closedSubHom e f he hf hn).choose_spec.1

theorem closedSubExtension_apply (x : E) : closedSubExtension e f he hf hn (e x) = f x :=
  (exists_bijective_closedSubHom e f he hf hn).choose_spec.2 x

end Abstract

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G)

local instance modelCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]

local notation "π" => faithfulCoefficientRepresentation D

def inducedModel : UniversalSub.{max u v, v} μ (inducedAction L β) →⋆ₙₐ[ℂ]
    InducedSub.{u, v} μ L β π :=
  closedSubExtension (E := HaarCrossedProduct (inducedAction L β) μ)
    (universalComparisonInduced.{u, v} μ L β) (inducedComparisonModel.{u, v} μ L β)
    (universalComparisonInduced_mem_closure.{u, v} μ L β)
    (inducedComparisonModel_mem_closure.{u, v} μ L β) (norm_val_inducedComparisonModel.{u, v} μ L β)

theorem inducedModel_bijective : Bijective (inducedModel.{u, v} μ L β) :=
  closedSubExtension_bijective _ _ _ _ _

theorem inducedModel_apply (f : HaarCrossedProduct (inducedAction L β) μ) :
    inducedModel.{u, v} μ L β (universalComparisonInduced.{u, v} μ L β f) =
      inducedComparisonModel.{u, v} μ L β f :=
  closedSubExtension_apply _ _ _ _ _ f

end Bost.Criterion.Haar.Green

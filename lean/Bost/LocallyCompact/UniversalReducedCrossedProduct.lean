module

public import Bost.LocallyCompact.ReducedCrossedProduct
public import OAI.Analysis.WeakInfiniteness.FaithfulRepresentation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder
open OAI.WeakPureInfiniteness

namespace Bost.LocallyCompact

variable (A : Type*) [NonUnitalCStarAlgebra A]

def faithfulCoefficientHilbert : ComplexHilbert :=
  (exists_faithful_representation A).choose

def faithfulCoefficientRepresentation : A →⋆ₙₐ[ℂ]
    (faithfulCoefficientHilbert A →L[ℂ] faithfulCoefficientHilbert A) :=
  (exists_faithful_representation A).choose_spec.choose

theorem faithfulCoefficientRepresentation_injective : Function.Injective (faithfulCoefficientRepresentation A) :=
  (exists_faithful_representation A).choose_spec.choose_spec

variable {A} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "ρ" => faithfulCoefficientRepresentation A

abbrev UniversalReducedHaarCrossedProduct := reducedHaarStarSubalgebra α μ (ρ).toNonUnitalAlgHom
  (NonUnitalStarAlgHom.norm_apply_le (ρ)) (map_star (ρ))

@[instance_reducible] def closedSubalgebraCStar {D : Type*} [NonUnitalCStarAlgebra D]
    (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D)) : NonUnitalCStarAlgebra ↥S :=
  letI : IsClosed (S : Set D) := hS
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S

@[instance_reducible] def universalReducedHaarCStarAlgebra : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct α μ) :=
  closedSubalgebraCStar (UniversalReducedHaarCrossedProduct α μ) isClosed_closure

def universalRegularHaarComparison :=
  regularHaarStarComparison α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le (ρ)) (map_star (ρ))

theorem norm_universalRegularHaarComparison_le (a : HaarCrossedProduct α μ) :
    ‖universalRegularHaarComparison α μ a‖ ≤ ‖a‖ :=
  norm_regularHaarStarComparison_le α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le (ρ)) (map_star (ρ)) a

theorem denseRange_universalRegularHaarComparison : DenseRange (universalRegularHaarComparison α μ) :=
  denseRange_regularHaarStarComparison α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le (ρ)) (map_star (ρ))

end Bost.LocallyCompact

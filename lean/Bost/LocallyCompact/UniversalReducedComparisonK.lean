module

public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact

variable {A G : Type*} [NonUnitalCStarAlgebra A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

theorem continuous_universalRegularHaarComparison : Continuous (universalRegularHaarComparison α μ) :=
  AddMonoidHomClass.continuous_of_bound (universalRegularHaarComparison α μ) 1
    (fun a => (norm_universalRegularHaarComparison_le α μ a).trans_eq (one_mul _).symm)

section Subalgebra

variable {E D : Type*}
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
    (S : NonUnitalSubalgebra ℂ D)

local instance comparisonSubalgebraRing : NonUnitalNormedRing ↥S :=
  NonUnitalSubalgebra.nonUnitalNormedRing S

local instance comparisonSubalgebraSpace : NormedSpace ℂ ↥S :=
  Submodule.normedSpace S.toSubmodule

local instance comparisonSubalgebraAdd : AddCommMonoid ↥S :=
  (comparisonSubalgebraRing S).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance comparisonSubalgebraModule : Module ℂ ↥S :=
  (comparisonSubalgebraSpace S).toModule

local instance comparisonSubalgebraTower : IsScalarTower ℂ ↥S ↥S where
  smul_assoc c a b := Subtype.ext (smul_assoc c a.val b.val)

local instance comparisonSubalgebraComm : SMulCommClass ℂ ↥S ↥S where
  smul_comm c a b := Subtype.ext (smul_comm c a.val b.val)

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def subalgebraComparisonK (f : E →ₙₐ[ℂ] ↥S) (hf : Continuous f) (j : ℤ) :=
  nonUnitalKComparisonMap (E := E) (R := ↥S) f hf j

end Subalgebra

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

section RegularRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (ρ : A →ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

local notation "Crossed" => HaarCrossedProduct α μ
local notation "V" => HaarL2 (H := H) μ
local notation "Operators" => V →L[ℂ] V
local notation "RangeClosure" => reducedHaarSubalgebra α μ ρ hρ

local instance comparisonOperatorTower : IsScalarTower ℂ Operators Operators where
  smul_assoc _ _ _ := ContinuousLinearMap.ext fun _ => rfl

local instance comparisonOperatorComm : SMulCommClass ℂ Operators Operators where
  smul_comm c a b := ContinuousLinearMap.ext fun x => (map_smul a c (b x)).symm

omit [α.PreservesStar] [InnerRegular μ] [BottData ℂ] [NeZero (BottData.d ℂ)] in
theorem continuous_regularHaarComparison : Continuous (regularHaarComparison α μ ρ hρ) :=
  AddMonoidHomClass.continuous_of_bound (regularHaarComparison α μ ρ hρ) 1
    (fun a => (norm_regularHaarComparison_le α μ ρ hρ a).trans_eq (one_mul _).symm)

def regularHaarComparisonK (j : ℤ) :=
  subalgebraComparisonK (E := Crossed) (D := Operators) (RangeClosure) (regularHaarComparison α μ ρ hρ)
    (continuous_regularHaarComparison α μ ρ hρ) j

end RegularRepresentation

def bundledHaarComparisonK (H : OAI.WeakPureInfiniteness.ComplexHilbert)
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (j : ℤ) :=
  regularHaarComparisonK (H := H.Carrier) α μ ρ.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le ρ) j

def universalRegularHaarComparisonK (j : ℤ) :=
  bundledHaarComparisonK α μ (faithfulCoefficientHilbert A) (faithfulCoefficientRepresentation A) j

end Bost.LocallyCompact

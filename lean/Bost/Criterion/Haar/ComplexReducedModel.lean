module

public import Bost.Criterion.Haar.ReducedComparison
public import Bost.Criterion.Haar.ReducedUntwistK
public import Bost.LocallyCompact.HaarReducedRegularComparison
public import Bost.Statement.Reduced

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic KK LocallyCompact Statement

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

section CStar

variable {A : Type u} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
  [α.StronglyContinuous] [α.PreservesStar]

local notation "D" => GAlgebra.ofCStar A α
local notation "P" => toReduced μ D
local notation "Q" => universalRegularHaarComparison α μ
local notation "H" => faithfulCoefficientHilbert A
local notation "σ" => faithfulCoefficientRepresentation A
local notation "L" => HaarCrossedProduct α μ
local notation "U" => (UniversalReducedHaarCrossedProduct α μ)
local notation "R" => Reduced μ D

local instance complexModelOrder : PartialOrder A := CStarAlgebra.spectralOrder _
local instance complexModelStarOrder : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
local instance complexModelActionStrong : (D).action.StronglyContinuous := inferInstanceAs α.StronglyContinuous
local instance complexModelActionStar : (D).action.PreservesStar := inferInstanceAs α.PreservesStar
local instance complexModelUniversalCStar : NonUnitalCStarAlgebra (U) := universalReducedHaarCStarAlgebra α μ

local instance complexModelUniversalRing : NonUnitalNormedRing (U) :=
  (complexModelUniversalCStar (μ := μ) (α := α)).toNonUnitalNormedRing

local instance complexModelUniversalModule : NormedSpace ℂ (U) :=
  (complexModelUniversalCStar (μ := μ) (α := α)).toNormedSpace

local instance complexModelUniversalAdd : AddCommMonoid (U) :=
  (complexModelUniversalRing (μ := μ) (α := α)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid


def complexModelFaithful : RegularRep D where
  «H» := (H)
  real := NormedSpace.complexToReal
  π := σ
  le := NonUnitalStarAlgHom.norm_apply_le (σ)

theorem complexModel_norm (a : L) : ‖(P) a‖ = ‖(Q) a‖ := by
  apply le_antisymm
  · apply norm_toReduced_le_of_regular μ D a _ (norm_nonneg _)
    intro r
    exact norm_haarRegular_le_of_faithful α μ r.π (σ)
      (faithfulCoefficientRepresentation_injective A) (show Lp A 1 μ from a)
  · exact norm_regular_le_toReduced μ D a (complexModelFaithful α)

def complexReducedModel : IsometricStarAlgebraEquiv ℂ (U) (R) :=
  completeDenseStarEquiv (Q) (P) (denseRange_universalRegularHaarComparison α μ)
    (denseRange_toReduced μ D) (complexModel_norm μ α)

theorem complexReducedModel_apply (a : L) :
    isometricStarForward (complexReducedModel μ α) ((Q) a) = (P) a :=
  extendDenseStarHom_apply (Q) (P) (denseRange_universalRegularHaarComparison α μ)
    (fun a => (complexModel_norm μ α a).le) a

end CStar

end Bost.Criterion.Haar

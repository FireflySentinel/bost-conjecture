module

public import Bost.KK.Bott11.DiracFields

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction ENNReal

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance cycleFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance cycleStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

attribute [local irreducible] rho flipOp

def diracCycle : (planeObj X).Cycle X where
  E := diracModule X
  countablyGenerated := BottScalarCycle.tensor_countablyGenerated X H
  grading := diracGradingOp X
  grading_star := diracGradingOp_star X
  grading_square := diracGradingOp_square X
  grading_equivariant := diracGradingOp_equivariant X
  representation := diracRep X
  representation_star := diracRep_star X
  representation_bound := diracRep_bound X
  representation_even := diracRep_even X
  representation_equivariant := diracRep_equivariant X
  operator := diracOp X
  operator_odd := diracOp_odd X
  compact_commutator := diracRep_commutator X
  compact_square := diracRep_square X
  compact_adjoint := diracRep_adjoint X
  compact_equivariance := diracRep_equivariance X
  continuous_domain := (planeObj X).continuous
  continuous_codomain := X.continuous
  continuous_module := inferInstance
  continuous_equivariance_defect := diracRep_continuous_defect X

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def diracClass : planeObj X ⟶ X := cls (diracCycle X)

end Bost.KK.Bott11

module

public import Bost.KK.Bott11.ProductRhoCompact
public import Bost.KK.Bott11.DiracAlgebra

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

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
local notation "K" => Osc.HZ
local notation "N" => HilbertTensor.hilb M H
local notation "P" => HilbertTensor.hilb M K
local notation "W" => C₀(Plane.Euc, B₀)

local instance productValueFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productValueStarN : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

local instance productValueStarP : StarRing (P).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable P

attribute [local irreducible] rho flipOp diracValue

theorem mixedAmp_diracValue_compact (D : H →L[ℝ] K)
    (hD : ∀ φ : C₀(Plane.Euc, ℝ), IsCompactOperator (D.comp (Plane.rep ℝ φ.toBCF))) (f : sub X) :
    (mixedAmp H K B₀ M D).comp (diracValue X f) ∈ (N).mixedCompactOperators (P) := by
  have e : (mixedAmp H K B₀ M D).comp (diracValue X f) =
      (mixedAmp H K B₀ M D).comp (rho X (evenPart X f)) +
        ((mixedAmp H K B₀ M D).comp (rho X (oddPart X f))).comp
          (amp2 X (Plane.reflection ℝ)).val := by
    rw [diracValue, pairValue, comp_add]
    unfold flipOp
    rfl
  rw [e]
  exact add_mem (mixedAmp_rho_compact X D hD _)
    (mixedCompact_comp_adjointable (N) (P) (mixedAmp_rho_compact X D hD _) _)

end Bost.KK.Bott11

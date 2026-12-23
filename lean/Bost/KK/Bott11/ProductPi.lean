module

public import Bost.KK.Bott11.DiracCycle

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal Suspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "N" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance productAlphaFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productAlphaStar : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

attribute [local irreducible] rho flipOp diracValue

def piCLM : sub X →L[ℝ] ((N).V →L[ℝ] (N).V) :=
  LinearMap.mkContinuous
    { toFun := diracValue X
      map_add' := fun f g => by
        rw [diracValue, diracValue, diracValue, pairValue, pairValue, pairValue, evenPart_add,
          oddPart_add, rho_add, rho_add, add_mul]
        abel
      map_smul' := fun r f => by
        rw [diracValue, diracValue, pairValue, pairValue, evenPart_smul, oddPart_smul, rho_smul,
          rho_smul, RingHom.id_apply, smul_add, smul_mul_assoc] } 1
    (fun f => by rw [one_mul]; exact norm_diracValue_le X f)

theorem piCLM_apply (f : sub X) : piCLM X f = diracValue X f := by rfl

theorem rho_section_tmul (φ : C₀(Plane.Euc, ℝ)) (b : B₀) (v : H) (n : B₀) :
    rho X (scalarCoefficientSection φ b) (HilbertTensor.tmul M H v n) =
      HilbertTensor.tmul M H (Plane.rep ℝ φ.toBCF v) (b * n) := by
  unfold rho
  exact Plane.coefficientRepCLM_elementary_apply (𝕜 := ℝ) B₀ φ b v n

end Bost.KK.Bott11

module

public import Bost.KK.Bott11.DiracAct
public import Bost.KK.Bott11.DiracCompact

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

local instance algebraFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance algebraStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

attribute [local irreducible] rho flipOp

theorem grading_commutes_diracValue (a : sub X) :
    (amp2 X (Plane.gamma ℝ)).val * diracValue X a =
      diracValue X a * (amp2 X (Plane.gamma ℝ)).val := by
  have hs : ∀ S : Plane.SOp ℝ, (∀ φ : C₀(Plane.Euc, ℝ),
      Plane.gamma ℝ * Plane.rep ℝ φ.toBCF = Plane.rep ℝ φ.toBCF * Plane.gamma ℝ) → ∀ h : W,
      (amp2 X (Plane.gamma ℝ)).val * rho X h = rho X h * (amp2 X (Plane.gamma ℝ)).val := by
    intro _ hc h
    refine rho_induction X (fun h => (amp2 X (Plane.gamma ℝ)).val * rho X h =
      rho X h * (amp2 X (Plane.gamma ℝ)).val) ?_ ?_ ?_ h
    · exact isClosed_eq (continuous_const.mul (continuous_rho X))
        ((continuous_rho X).mul continuous_const)
    · intro f f' hf hf'
      rw [rho_add, mul_add, add_mul, hf, hf']
    · intro φ b
      rw [rho_elementary]
      exact Plane.commute_identity _ _ _ (((amp2_mul X _ _).trans
        ((congrArg (fun T => (amp2 X T).val) (hc φ)).trans (amp2_mul X _ _).symm)))
        (amp2_coeff_comm X _ _)
  have hrep (φ : C₀(Plane.Euc, ℝ)) :
      Plane.gamma ℝ * Plane.rep ℝ φ.toBCF = Plane.rep ℝ φ.toBCF * Plane.gamma ℝ := by
    rw [Plane.gamma, Plane.rep, Plane.tensorMat_mul, Plane.tensorMat_mul, mul_one, one_mul,
      one_mul, mul_one]
  have hflip : (amp2 X (Plane.gamma ℝ)).val * flipOp X =
      flipOp X * (amp2 X (Plane.gamma ℝ)).val := by
    have h : Plane.gamma ℝ * Plane.reflection ℝ = Plane.reflection ℝ * Plane.gamma ℝ := by
      rw [Plane.gamma, Plane.reflection, Plane.tensorMat_mul, Plane.tensorMat_mul, mul_one, one_mul,
        one_mul, mul_one]
    unfold flipOp
    exact (amp2_mul X _ _).trans
      ((congrArg (fun T => (amp2 X T).val) h).trans (amp2_mul X _ _).symm)
  have h := hs 1 hrep
  unfold diracValue pairValue
  exact Plane.commute_sum_identity _ _ _ _ (h (evenPart X a)) (h (oddPart X a)) hflip

theorem diracValue_commutator (a : sub X) :
    operatorValue X * diracValue X a - diracValue X a * operatorValue X ∈
      (L).compactOperators :=
  Plane.add_commutator_mem _ _ _ _ (even_commutator X _ (mirror_evenPart X a))
    (odd_commutator X _ (mirror_oddPart X a))

theorem diracValue_square (a : sub X) :
    (operatorValue X * operatorValue X - 1) * diracValue X a ∈ (L).compactOperators := by
  have h : (amp2 X (1 - Plane.F ℝ * Plane.F ℝ)).val = 1 - operatorValue X * operatorValue X := by
    unfold operatorValue
    rw [amp2_mul]
    exact congrArg Subtype.val ((map_sub (scalarAmpCLM' H B₀ M) 1 _).trans
      (congrArg (· - amp2 X (Plane.F ℝ * Plane.F ℝ)) (map_one (scalarAmpCLM' H B₀ M))))
  have hd : diracValue X a * (1 - operatorValue X * operatorValue X) ∈ (L).compactOperators := by
    rw [← h]
    unfold diracValue pairValue
    rw [add_mul]
    exact add_mem (defect_compact X _) (reflected_defect_compact X _)
  have hc := diracValue_commutator X a
  have hl : ∀ T : (L).V →L[ℝ] (L).V, T ∈ (L).compactOperators →
      operatorValue X * T ∈ (L).compactOperators ∧ T * operatorValue X ∈ (L).compactOperators :=
    fun _ hT => ⟨(L).adjointable_mul_mem_compact (amp2 X (Plane.F ℝ)) hT,
      (L).mul_adjointable_mem_compact (amp2 X (Plane.F ℝ)) hT⟩
  rw [Plane.square_identity' (operatorValue X) (diracValue X a)]
  exact add_mem (add_mem (neg_mem hd) (hl _ hc).1) (hl _ hc).2

end Bost.KK.Bott11

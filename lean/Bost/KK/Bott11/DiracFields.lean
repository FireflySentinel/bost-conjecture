module

public import Bost.KK.Bott11.DiracAlgebra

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

local instance fieldsFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance fieldsStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

attribute [local irreducible] rho flipOp diracValue


def diracGradingOp : (diracModule X).hilbert.adjointable := amp2 X (Plane.gamma ℝ)

def diracOp : (diracModule X).hilbert.adjointable := amp2 X (Plane.F ℝ)

theorem diracOp_val : (diracOp X).val = operatorValue X := by rfl

theorem diracGradingOp_star : star (diracGradingOp X) = diracGradingOp X :=
  (map_star (scalarAmpCLM' H B₀ M) _).symm.trans (congrArg _ (Plane.gamma_star ℝ))

theorem diracGradingOp_square : diracGradingOp X * diracGradingOp X = 1 :=
  (map_mul (scalarAmpCLM' H B₀ M) _ _).symm.trans
    ((congrArg _ (Plane.gamma_square ℝ)).trans (map_one (scalarAmpCLM' H B₀ M)))

theorem diracGradingOp_equivariant (g : G) :
    (diracModule X).translate g (diracGradingOp X) = diracGradingOp X :=
  BottScalarCycle.amp_equivariant X H spinorUnit norm_spinorUnit g (Plane.gamma ℝ)

theorem diracOp_odd : diracGradingOp X * diracOp X = -(diracOp X * diracGradingOp X) :=
  (map_mul (scalarAmpCLM' H B₀ M) _ _).symm.trans
    ((congrArg _ (Plane.gamma_F ℝ)).trans ((map_neg (scalarAmpCLM' H B₀ M) _).trans
      (congrArg Neg.neg (map_mul (scalarAmpCLM' H B₀ M) _ _))))

theorem diracOp_star : star (diracOp X) = diracOp X :=
  (map_star (scalarAmpCLM' H B₀ M) _).symm.trans (congrArg _ (Plane.F_star ℝ))

def diracRep : sub X →ₙₐ[ℝ] ((diracModule X).hilbert.V →L[ℝ] (diracModule X).hilbert.V) where
  toFun := diracValue X
  map_smul' r a := congrArg Subtype.val (map_smul (diracHom X) r a)
  map_zero' := congrArg Subtype.val (map_zero (diracHom X))
  map_add' a b := congrArg Subtype.val (map_add (diracHom X) a b)
  map_mul' a b := diracValue_mul X a b

theorem diracRep_apply (a : sub X) : diracRep X a = diracValue X a := by rfl

theorem diracRep_star (a : sub X) : (diracModule X).hilbert.IsAdjoint (diracRep X a) (diracRep X (star a)) := by
  rw [diracRep_apply, diracRep_apply]
  exact isAdjoint_diracValue X a

theorem diracRep_bound (a : sub X) : ‖diracRep X a‖ ≤ ‖a‖ := by
  rw [diracRep_apply]
  exact norm_diracValue_le X a

theorem diracRep_even (a : sub X) :
    (diracGradingOp X).val * diracRep X a = diracRep X a * (diracGradingOp X).val := by
  rw [diracRep_apply]
  exact grading_commutes_diracValue X a

theorem diracRep_equivariant (g : G) (a : sub X) :
    (diracModule X).translateMap g (diracRep X a) = diracRep X (subAction X g a) := by
  rw [diracRep_apply, diracRep_apply]
  exact diracValue_translateMap X g a

theorem diracRep_commutator (a : sub X) :
    (diracOp X).val * diracRep X a - diracRep X a * (diracOp X).val ∈ (diracModule X).hilbert.compactOperators := by
  rw [diracRep_apply, diracOp_val]
  exact diracValue_commutator X a

theorem diracRep_square (a : sub X) :
    ((diracOp X).val * (diracOp X).val - 1) * diracRep X a ∈ (diracModule X).hilbert.compactOperators := by
  rw [diracRep_apply, diracOp_val]
  exact diracValue_square X a

theorem diracRep_adjoint (a : sub X) :
    ((diracOp X).val - (star (diracOp X)).val) * diracRep X a ∈ (diracModule X).hilbert.compactOperators := by
  rw [diracOp_star, sub_self, zero_mul]
  exact Submodule.zero_mem _

theorem diracOp_translateMap (g : G) :
    (diracModule X).translateMap g (diracOp X).val = (diracOp X).val := by
  rw [diracOp_val]
  exact operatorValue_translateMap X g

theorem diracRep_equivariance (g : G) (a : sub X) :
    ((diracModule X).translateMap g (diracOp X).val - (diracOp X).val) * diracRep X a ∈
      (diracModule X).hilbert.compactOperators := by
  rw [diracOp_translateMap, sub_self, zero_mul]
  exact Submodule.zero_mem _

theorem diracRep_continuous_defect (a : sub X) : Continuous fun g : G =>
    ((diracModule X).translateMap g (diracOp X).val - (diracOp X).val) * diracRep X a := by
  have e : (fun g : G => ((diracModule X).translateMap g (diracOp X).val - (diracOp X).val) *
      diracRep X a) = fun _ => 0 := by
    funext g
    rw [diracOp_translateMap, sub_self, zero_mul]
  rw [e]
  exact continuous_const

end Bost.KK.Bott11

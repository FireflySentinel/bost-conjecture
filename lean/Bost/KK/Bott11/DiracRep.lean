module

public import Bost.KK.Bott11.DiracParts
public import Bost.KK.Bott11.Plane.CoefficientRep
public import Bost.KK.Bott11.Plane.Operator
public import Bost.KK.Bott11.Plane.Identities
public import Bost.KK.BottScalarCycle

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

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

local instance diracFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance diracStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

abbrev amp2 (S : Plane.SOp ℝ) : (L).adjointable := scalarAmpCLM' H B₀ M S

def rho (f : W) : (L).V →L[ℝ] (L).V := Plane.coefficientRepresentation B₀ f

def flipOp : (L).V →L[ℝ] (L).V := (amp2 X (Plane.reflection ℝ)).val

theorem rho_add (f g : W) : rho X (f + g) = rho X f + rho X g :=
  map_add (Plane.coefficientRepresentation B₀) f g

theorem rho_mul (f g : W) : rho X (f * g) = rho X f * rho X g :=
  map_mul (Plane.coefficientRepresentation B₀) f g

theorem rho_neg (f : W) : rho X (-f) = -rho X f :=
  map_neg (Plane.coefficientRepresentation B₀) f

theorem rho_sub (f g : W) : rho X (f - g) = rho X f - rho X g :=
  map_sub (Plane.coefficientRepresentation B₀) f g

theorem rho_smul (r : ℝ) (f : W) : rho X (r • f) = r • rho X f :=
  map_smul (Plane.coefficientRepresentation B₀) r f

theorem rho_zero : rho X 0 = 0 := map_zero (Plane.coefficientRepresentation B₀)

theorem amp2_tmul (S : Plane.SOp ℝ) (v : H) (b : (M).V) :
    (amp2 X S).val (HilbertTensor.tmul M H v b) = HilbertTensor.tmul M H (S v) b :=
  scalarAmpCLM'_tmul H B₀ M S v b

theorem amp2_coeff_comm (S : Plane.SOp ℝ) (T : (M).adjointable) :
    (amp2 X S).val * (coeffAmp H B₀ M T).val = (coeffAmp H B₀ M T).val * (amp2 X S).val := by
  apply HilbertTensor.ext_tmul M H
  intro v b
  change (amp2 X S).val ((coeffAmp H B₀ M T).val (HilbertTensor.tmul M H v b)) =
    (coeffAmp H B₀ M T).val ((amp2 X S).val (HilbertTensor.tmul M H v b))
  rw [coeffAmp_tmul, amp2_tmul, amp2_tmul, coeffAmp_tmul]

theorem amp2_mul (S T : Plane.SOp ℝ) :
    (amp2 X S).val * (amp2 X T).val = (amp2 X (S * T)).val :=
  congrArg Subtype.val (map_mul (scalarAmpCLM' H B₀ M) S T).symm

theorem rho_elementary (φ : C₀(Plane.Euc, ℝ)) (b : B₀) :
    rho X (scalarCoefficientSection φ b) =
      (amp2 X (Plane.rep ℝ φ.toBCF)).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val :=
  Plane.coefficientRepCLM_elementary (𝕜 := ℝ) B₀ φ b

theorem continuous_rho : Continuous (rho X) := (Plane.coefficientRepCLM (𝕜 := ℝ) B₀).continuous

theorem rho_induction (p : W → Prop) (hp : IsClosed {f | p f}) (ha : ∀ f g, p f → p g → p (f + g))
    (he : ∀ (φ : C₀(Plane.Euc, ℝ)) (b : B₀), p (scalarCoefficientSection φ b)) : ∀ f, p f :=
  Plane.dense_coefficient_induction (𝕜 := ℝ) B₀ p hp ha he

theorem mirrorCLM_section (φ : C₀(Plane.Euc, ℝ)) (b : B₀) :
    mirrorCLM (scalarCoefficientSection φ b) = scalarCoefficientSection (mirrorCLM φ) b :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

theorem reflection_rep (φ : C₀(Plane.Euc, ℝ)) :
    Plane.reflection ℝ * Plane.rep ℝ φ.toBCF =
      Plane.rep ℝ (mirrorCLM φ).toBCF * Plane.reflection ℝ := by
  have h : Plane.reflect ℝ * Plane.mulOp φ.toBCF =
      Plane.mulOp (mirrorCLM φ).toBCF * Plane.reflect ℝ := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Plane.reflect ℝ (Plane.mulOp φ.toBCF x) =
      Plane.mulOp (mirrorCLM φ).toBCF (Plane.reflect ℝ x)
    rw [Plane.reflect_mulOp]
    rfl
  rw [Plane.reflection, Plane.rep, Plane.rep, Plane.tensorMat_mul, Plane.tensorMat_mul, one_mul, h]

theorem flipOp_elementary (φ : C₀(Plane.Euc, ℝ)) (b : B₀) :
    flipOp X * rho X (scalarCoefficientSection φ b) =
      rho X (scalarCoefficientSection (mirrorCLM φ) b) * flipOp X := by
  rw [rho_elementary, rho_elementary]
  change (amp2 X (Plane.reflection ℝ)).val * ((amp2 X (Plane.rep ℝ φ.toBCF)).val *
      (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val) =
    (amp2 X (Plane.rep ℝ (mirrorCLM φ).toBCF)).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val *
      (amp2 X (Plane.reflection ℝ)).val
  have h₁ : (amp2 X (Plane.reflection ℝ)).val * (amp2 X (Plane.rep ℝ φ.toBCF)).val =
      (amp2 X (Plane.rep ℝ (mirrorCLM φ).toBCF)).val * (amp2 X (Plane.reflection ℝ)).val :=
    (amp2_mul X _ _).trans ((congrArg (fun T => (amp2 X T).val) (reflection_rep φ)).trans
      (amp2_mul X _ _).symm)
  exact Plane.move_identity _ _ _ _ h₁ (amp2_coeff_comm X _ _)

attribute [local irreducible] rho flipOp

theorem flip_rho (f : W) : flipOp X * rho X f = rho X (mirrorCLM f) * flipOp X := by
  refine rho_induction X (fun f => flipOp X * rho X f = rho X (mirrorCLM f) * flipOp X) ?_ ?_ ?_ f
  · exact isClosed_eq (continuous_const.mul (continuous_rho X))
      (((continuous_rho X).comp mirrorCLM.continuous).mul continuous_const)
  · intro f g hf hg
    rw [rho_add, map_add mirrorCLM, rho_add, mul_add, add_mul, hf, hg]
  · intro φ b
    rw [mirrorCLM_section]
    exact flipOp_elementary X φ b

theorem flip_flip : flipOp X * flipOp X = 1 := by
  have h : Plane.reflection ℝ * Plane.reflection ℝ = 1 := by
    have h' : Plane.reflect ℝ * Plane.reflect ℝ = 1 :=
      ContinuousLinearMap.ext fun x => Plane.reflect_reflect ℝ x
    rw [Plane.reflection, Plane.tensorMat_mul, one_mul, h', Plane.tensorMat_one_one]
  have h1 : (amp2 X (Plane.reflection ℝ)).val * (amp2 X (Plane.reflection ℝ)).val = 1 := by
    rw [amp2_mul, h]
    exact congrArg Subtype.val (map_one (scalarAmpCLM' H B₀ M))
  unfold flipOp
  exact h1

end Bost.KK.Bott11

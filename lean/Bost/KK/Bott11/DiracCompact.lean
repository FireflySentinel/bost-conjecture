module

public import Bost.KK.Bott11.DiracRep
public import Bost.KK.Bott11.Plane.Compactness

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

local instance compactFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance compactStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

attribute [local irreducible] rho flipOp

theorem c0_vanishes (f : C₀(Plane.Euc, ℝ)) : Plane.Vanishes f.toBCF := by
  intro ε hε
  obtain ⟨r, hr⟩ := ZeroAtInftyContinuousMapClass.norm_le f ε hε
  exact ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht =>
    (hr t ((le_max_right _ _).trans_lt ht)).le⟩

theorem coeff_compact (T : Plane.SOp ℝ) (hT : IsCompactOperator T) (b : B₀) :
    (amp2 X T).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val ∈ (L).compactOperators := by
  apply scalarCoeffAmpCompact H B₀ M
  · exact compactOperator_mem_scalar H _ hT
  · exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)

theorem isClosed_compacts {Y : Type*} [TopologicalSpace Y] (F : Y → ((L).V →L[ℝ] (L).V))
    (hF : Continuous F) : IsClosed {y | F y ∈ (L).compactOperators} :=
  (Submodule.isClosed_topologicalClosure _).preimage hF

theorem elementary_defect (a : W) (S : Plane.SOp ℝ)
    (hS : ∀ φ : C₀(Plane.Euc, ℝ), IsCompactOperator (Plane.rep ℝ φ.toBCF * S)) :
    rho X a * (amp2 X S).val ∈ (L).compactOperators := by
  refine rho_induction X (fun a => rho X a * (amp2 X S).val ∈ (L).compactOperators) ?_ ?_ ?_ a
  · exact isClosed_compacts X (fun a => rho X a * (amp2 X S).val)
      ((continuous_rho X).mul continuous_const)
  · intro f g hf hg
    rw [rho_add, add_mul]
    exact add_mem hf hg
  · intro φ b
    have h : rho X (scalarCoefficientSection φ b) * (amp2 X S).val =
        (amp2 X (Plane.rep ℝ φ.toBCF * S)).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val := by
      rw [rho_elementary]
      exact Plane.pass_identity _ _ _ _ (amp2_coeff_comm X S _).symm (amp2_mul X _ _)
    rw [h]
    exact coeff_compact X _ (hS φ) b

theorem defect_compact (a : W) :
    rho X a * (amp2 X (1 - Plane.F ℝ * Plane.F ℝ)).val ∈ (L).compactOperators :=
  elementary_defect X a _ fun φ => Plane.rep_defect_compact ℝ _ (c0_vanishes φ)

theorem reflected_defect_compact (a : W) :
    rho X a * flipOp X * (amp2 X (1 - Plane.F ℝ * Plane.F ℝ)).val ∈ (L).compactOperators := by
  have h : flipOp X * (amp2 X (1 - Plane.F ℝ * Plane.F ℝ)).val =
      (amp2 X (Plane.reflection ℝ * (1 - Plane.F ℝ * Plane.F ℝ))).val := by
    unfold flipOp
    exact amp2_mul X _ _
  rw [mul_assoc, h]
  exact elementary_defect X a _ fun φ => by
    rw [← mul_assoc]
    exact Plane.rep_reflection_defect_compact ℝ _ (c0_vanishes φ)

def operatorValue : (L).V →L[ℝ] (L).V := (amp2 X (Plane.F ℝ)).val

theorem commutator_elementary (S : Plane.SOp ℝ)
    (hS : IsCompactOperator (Plane.F ℝ * S - S * Plane.F ℝ : Plane.SOp ℝ)) (b : B₀) :
    operatorValue X * ((amp2 X S).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val) -
      (amp2 X S).val * (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val * operatorValue X ∈
        (L).compactOperators := by
  have h : (amp2 X (Plane.F ℝ * S - S * Plane.F ℝ)).val =
      (amp2 X (Plane.F ℝ)).val * (amp2 X S).val - (amp2 X S).val * (amp2 X (Plane.F ℝ)).val := by
    rw [amp2_mul, amp2_mul]
    exact congrArg Subtype.val (map_sub (scalarAmpCLM' H B₀ M) _ _)
  have h' := Plane.commutator_identity (amp2 X (Plane.F ℝ)).val (amp2 X S).val
    (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val (amp2_coeff_comm X (Plane.F ℝ) _)
  unfold operatorValue
  rw [h', ← h]
  exact coeff_compact X _ hS b

theorem even_commutator (e : W) (he : mirrorCLM e = e) :
    operatorValue X * rho X e - rho X e * operatorValue X ∈ (L).compactOperators := by
  have main : ∀ a : W, operatorValue X * rho X (a + mirrorCLM a) -
      rho X (a + mirrorCLM a) * operatorValue X ∈ (L).compactOperators := by
    intro a
    refine rho_induction X (fun a => operatorValue X * rho X (a + mirrorCLM a) -
      rho X (a + mirrorCLM a) * operatorValue X ∈ (L).compactOperators) ?_ ?_ ?_ a
    · have hc : Continuous fun a : W => rho X (a + mirrorCLM a) :=
        (continuous_rho X).comp (continuous_id.add mirrorCLM.continuous)
      exact isClosed_compacts X (fun a => operatorValue X * rho X (a + mirrorCLM a) -
        rho X (a + mirrorCLM a) * operatorValue X)
        ((continuous_const.mul hc).sub (hc.mul continuous_const))
    · intro f g hf hg
      have h : f + g + mirrorCLM (f + g) = (f + mirrorCLM f) + (g + mirrorCLM g) := by
        rw [map_add]
        abel
      rw [h, rho_add]
      exact Plane.add_commutator_mem _ _ _ _ hf hg
    · intro φ b
      have h : scalarCoefficientSection φ b + mirrorCLM (scalarCoefficientSection φ b) =
          scalarCoefficientSection (φ + mirrorCLM φ) b := by
        rw [mirrorCLM_section]
        exact ZeroAtInftyContinuousMap.ext fun t => (add_smul (φ t) (mirrorCLM φ t) b).symm
      rw [h, rho_elementary]
      refine commutator_elementary X _ (Plane.F_rep_compact ℝ _
        (c0_vanishes _) ?_) b
      ext t
      change φ (Plane.mirror t) + φ (Plane.mirror (Plane.mirror t)) =
        φ t + φ (Plane.mirror t)
      rw [Plane.mirror_mirror, add_comm]
  have h := main e
  rw [he, rho_add] at h
  exact Plane.half_commutator_mem _ _ _ h

theorem odd_commutator (o : W) (ho : mirrorCLM o = -o) :
    operatorValue X * (rho X o * flipOp X) - rho X o * flipOp X * operatorValue X ∈
      (L).compactOperators := by
  have main : ∀ a : W, operatorValue X * (rho X (a - mirrorCLM a) * flipOp X) -
      rho X (a - mirrorCLM a) * flipOp X * operatorValue X ∈ (L).compactOperators := by
    intro a
    refine rho_induction X (fun a => operatorValue X * (rho X (a - mirrorCLM a) * flipOp X) -
      rho X (a - mirrorCLM a) * flipOp X * operatorValue X ∈ (L).compactOperators) ?_ ?_ ?_ a
    · have hc : Continuous fun a : W => rho X (a - mirrorCLM a) * flipOp X :=
        ((continuous_rho X).comp (continuous_id.sub mirrorCLM.continuous)).mul continuous_const
      exact isClosed_compacts X (fun a => operatorValue X * (rho X (a - mirrorCLM a) * flipOp X) -
        rho X (a - mirrorCLM a) * flipOp X * operatorValue X)
        ((continuous_const.mul hc).sub (hc.mul continuous_const))
    · intro f g hf hg
      have h : f + g - mirrorCLM (f + g) = (f - mirrorCLM f) + (g - mirrorCLM g) := by
        rw [map_add]
        abel
      rw [h, rho_add, add_mul]
      exact Plane.add_commutator_mem _ _ _ _ hf hg
    · intro φ b
      have h : scalarCoefficientSection φ b - mirrorCLM (scalarCoefficientSection φ b) =
          scalarCoefficientSection (φ - mirrorCLM φ) b := by
        rw [mirrorCLM_section]
        exact ZeroAtInftyContinuousMap.ext fun t => (sub_smul (φ t) (mirrorCLM φ t) b).symm
      have h' : rho X (scalarCoefficientSection (φ - mirrorCLM φ) b) * flipOp X =
          (amp2 X (Plane.rep ℝ (φ - mirrorCLM φ).toBCF * Plane.reflection ℝ)).val *
            (coeffAmp H B₀ M (Plane.leftAdj B₀ b)).val := by
        rw [rho_elementary]
        unfold flipOp
        exact Plane.pass_identity _ _ _ _ (amp2_coeff_comm X _ _).symm (amp2_mul X _ _)
      rw [h, h']
      refine commutator_elementary X _ (Plane.F_rep_reflection_compact ℝ _
        (c0_vanishes _) ?_) b
      ext t
      change φ (Plane.mirror t) - φ (Plane.mirror (Plane.mirror t)) =
        -(φ t - φ (Plane.mirror t))
      rw [Plane.mirror_mirror, neg_sub]
  have h := main o
  rw [ho, sub_neg_eq_add, rho_add, add_mul] at h
  exact Plane.half_commutator_mem _ _ _ h

end Bost.KK.Bott11

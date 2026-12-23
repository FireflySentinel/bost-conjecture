module

public import Bost.KK.BottDirac.CoefficientAmp
public import Bost.KK.BottDirac.CoefficientCycleBase

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set Filter ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.BottDirac
open Analytic Statement Criterion.Universal BottTensor BottScalarCycle Suspension

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option Elab.async true

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B₀)
local notation "H" => HS 𝕜
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Euc,B₀)
local notation "A" => C₀(openCube 8,B₀)

local instance coefficientAlphaFact : Fact (IsCStar 𝕜 B₀) := ⟨X.admissible.2.1⟩
local instance coefficientAlphaStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

def diracRepresentation : A →ₙₐ[𝕜] ((L).V →L[𝕜] (L).V) :=
  (coefficientRepresentation (𝕜:=𝕜) B₀).comp (pullHom X)

theorem neg_commutator_eq {R : Type*} [Ring R] (a b : R) :
    (-a)*b - b*(-a) = -(a*b-b*a) := by
  rw [neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem square_commutator_eq {R : Type*} [Ring R] (a b : R) :
    (a*a-1)*b = b*(a*a-1) + a*(a*b-b*a) + (a*b-b*a)*a := by noncomm_ring

theorem negative_square_defect {R : Type*} [Ring R] (a b : R) :
    b*(a*a-1) = -(b*(1-a*a)) := by noncomm_ring

theorem compact_neg_commutator {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (S T : V →L[𝕜] V) (h : IsCompactOperator (S*T-T*S : V →L[𝕜] V)) :
    IsCompactOperator ((-S)*T-T*(-S) : V →L[𝕜] V) := by
  rw [neg_commutator_eq S T]
  exact h.neg

theorem compact_right_square_defect {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (S T : V →L[𝕜] V) (h₁ : IsCompactOperator (T*(1-S*S) : V →L[𝕜] V))
    (hc : IsCompactOperator (S*T-T*S : V →L[𝕜] V)) :
    IsCompactOperator ((S*S-1)*T : V →L[𝕜] V) := by
  have h : IsCompactOperator (T*(S*S-1) : V →L[𝕜] V) := by
    rw [negative_square_defect S T]
    exact h₁.neg
  rw [square_commutator_eq S T]
  exact (h.add (hc.clm_comp S)).add (hc.comp_clm S)

theorem compactHS_right (𝕜 : Type) [RCLike 𝕜] (S T : SOp 𝕜)
    (h₁ : IsCompactOperator (T * (1-S*S) : SOp 𝕜))
    (hc : IsCompactOperator (S*T-T*S : SOp 𝕜)) :
    IsCompactOperator ((S*S-1)*T : SOp 𝕜) :=
  compact_right_square_defect (𝕜:=𝕜) (V:=HS 𝕜) S T h₁ hc

theorem F_right_defect_compact (𝕜 : Type) [RCLike 𝕜] (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator ((F 𝕜 * F 𝕜 - 1) * rep 𝕜 f : SOp 𝕜) :=
  compactHS_right 𝕜 (F 𝕜) (rep 𝕜 f) (F_defect_compact 𝕜 f hf) (F_commutator_compact 𝕜 f hf)

theorem coeff_grading_even (f : W) :
    (diracGrading X).val * coefficientRepCLM (𝕜:=𝕜) B₀ f =
      coefficientRepCLM (𝕜:=𝕜) B₀ f * (diracGrading X).val := by
  refine dense_coefficient_induction (𝕜:=𝕜) B₀
    (fun f => (diracGrading X).val * coefficientRepCLM (𝕜:=𝕜) B₀ f =
      coefficientRepCLM (𝕜:=𝕜) B₀ f * (diracGrading X).val) ?_ ?_ ?_ f
  · exact isClosed_eq (continuous_const.mul (coefficientRepCLM (𝕜:=𝕜) B₀).continuous)
      ((coefficientRepCLM (𝕜:=𝕜) B₀).continuous.mul continuous_const)
  · intro f g hf hg
    rw [map_add,mul_add,add_mul,hf,hg]
  · intro φ b
    let D : (L).V →L[𝕜] (L).V := (diracGrading X).val
    let R : (L).V →L[𝕜] (L).V := coefficientRepCLM (𝕜:=𝕜) B₀ (scalarCoefficientSection φ b)
    let T : (L).V →L[𝕜] (L).V :=
      (matrixAmp X H (rep 𝕜 φ.toBCF)).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val
    change D * R = R * D
    have hRT : R = T := coefficientRepCLM_elementary (𝕜:=𝕜) B₀ φ b
    have hDT : D * T = T * D :=
      amp_commute_formula (𝕜:=𝕜) B₀ H (gamma 𝕜) (rep 𝕜 φ.toBCF)
        (leftAdj B₀ b) (rep_gamma 𝕜 φ.toBCF).symm
    exact (congrArg (fun Q : (L).V →L[𝕜] (L).V => D * Q) hRT).trans
      (hDT.trans (congrArg (fun Q : (L).V →L[𝕜] (L).V => Q * D) hRT.symm))

theorem coeff_commutator_compact (f : W) :
    (diracOperator X).val * coefficientRepCLM (𝕜:=𝕜) B₀ f -
      coefficientRepCLM (𝕜:=𝕜) B₀ f * (diracOperator X).val ∈ (L).compactOperators := by
  refine dense_coefficient_induction (𝕜:=𝕜) B₀
    (fun f => (diracOperator X).val * coefficientRepCLM (𝕜:=𝕜) B₀ f -
      coefficientRepCLM (𝕜:=𝕜) B₀ f * (diracOperator X).val ∈ (L).compactOperators) ?_ ?_ ?_ f
  · exact (L).isClosed_compactOperators.preimage
      ((continuous_const.mul (coefficientRepCLM (𝕜:=𝕜) B₀).continuous).sub
        ((coefficientRepCLM (𝕜:=𝕜) B₀).continuous.mul continuous_const))
  · intro f g hf hg
    rw [map_add,mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ hf hg
  · intro φ b
    let D : (L).V →L[𝕜] (L).V := (diracOperator X).val
    let R : (L).V →L[𝕜] (L).V := coefficientRepCLM (𝕜:=𝕜) B₀ (scalarCoefficientSection φ b)
    let T : (L).V →L[𝕜] (L).V :=
      (matrixAmp X H (rep 𝕜 φ.toBCF)).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val
    let C : SOp 𝕜 := (-F 𝕜) * rep 𝕜 φ.toBCF - rep 𝕜 φ.toBCF * (-F 𝕜)
    let S : (L).V →L[𝕜] (L).V := (matrixAmp X H C).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val
    change D * R - R * D ∈ (L).compactOperators
    have hRT : R = T := coefficientRepCLM_elementary (𝕜:=𝕜) B₀ φ b
    have hDT : D * T - T * D = S :=
      amp_commutator_formula (𝕜:=𝕜) B₀ H (-F 𝕜) (rep 𝕜 φ.toBCF) (leftAdj B₀ b)
    have hC : IsCompactOperator C := compact_neg_commutator (𝕜:=𝕜) (V:=H) (F 𝕜) (rep 𝕜 φ.toBCF)
      (F_commutator_compact 𝕜 φ.toBCF (c0_vanishes φ))
    have hS : S ∈ (L).compactOperators := coeff_compact_of_scalar X C hC b
    have he := (congrArg (fun Q : (L).V →L[𝕜] (L).V => D * Q - Q * D) hRT).trans hDT
    exact Eq.mpr (congrArg (fun Q : (L).V →L[𝕜] (L).V => Q ∈ (L).compactOperators) he) hS


theorem coeff_square_compact (f : W) :
    ((diracOperator X).val * (diracOperator X).val - 1) *
      coefficientRepCLM (𝕜:=𝕜) B₀ f ∈ (L).compactOperators := by
  refine dense_coefficient_induction (𝕜:=𝕜) B₀
    (fun f => ((diracOperator X).val * (diracOperator X).val - 1) *
      coefficientRepCLM (𝕜:=𝕜) B₀ f ∈ (L).compactOperators) ?_ ?_ ?_ f
  · exact (L).isClosed_compactOperators.preimage (continuous_const.mul (coefficientRepCLM (𝕜:=𝕜) B₀).continuous)
  · intro f g hf hg
    rw [map_add,mul_add]
    exact Submodule.add_mem _ hf hg
  · intro φ b
    let D : (L).V →L[𝕜] (L).V := (diracOperator X).val
    let R : (L).V →L[𝕜] (L).V := coefficientRepCLM (𝕜:=𝕜) B₀ (scalarCoefficientSection φ b)
    let T : (L).V →L[𝕜] (L).V :=
      (matrixAmp X H (rep 𝕜 φ.toBCF)).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val
    let C : SOp 𝕜 := (F 𝕜 * F 𝕜 - 1) * rep 𝕜 φ.toBCF
    let S : (L).V →L[𝕜] (L).V := (matrixAmp X H C).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val
    change (D * D - 1) * R ∈ (L).compactOperators
    have hRT : R = T := coefficientRepCLM_elementary (𝕜:=𝕜) B₀ φ b
    have hDT : (D * D - 1) * T = S :=
      amp_square_neg_formula (𝕜:=𝕜) B₀ H (F 𝕜) (rep 𝕜 φ.toBCF) (leftAdj B₀ b)
    have hC : IsCompactOperator C := F_right_defect_compact 𝕜 φ.toBCF (c0_vanishes φ)
    have hS : S ∈ (L).compactOperators := coeff_compact_of_scalar X C hC b
    have he := (congrArg (fun Q : (L).V →L[𝕜] (L).V => (D * D - 1) * Q) hRT).trans hDT
    exact Eq.mpr (congrArg (fun Q : (L).V →L[𝕜] (L).V => Q ∈ (L).compactOperators) he) hS


end Bost.KK.BottDirac

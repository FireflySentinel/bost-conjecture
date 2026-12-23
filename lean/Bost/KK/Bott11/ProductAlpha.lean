module

public import Bost.KK.Bott11.ProductPi
public import Bost.KK.Bott11.BottElement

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

local instance productConstFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productConstStar : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

attribute [local irreducible] rho flipOp diracValue

def leftMulC0 (a : B₀) : W →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        { toFun := fun s => a * h s
          continuous_toFun := continuous_const.mul h.continuous
          zero_at_infty' := by
            have hh := (show Filter.Tendsto h (Filter.cocompact Plane.Euc) (nhds 0) from
              h.zero_at_infty').const_mul a
            rwa [mul_zero] at hh }
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun s => mul_add a (f s) (g s)
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext fun s => mul_smul_comm r a (f s) } ‖a‖
    (fun h => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg h))).2
      fun s => (norm_mul_le a (h s)).trans
        (mul_le_mul_of_nonneg_left (h.toBCF.norm_coe_le_norm s) (norm_nonneg a)))

theorem leftMulC0_apply (a : B₀) (h : W) (s : Plane.Euc) : leftMulC0 X a h s = a * h s := by rfl

def leftCoeff (a : B₀) : (N).V →L[ℝ] (N).V :=
  (coeffAmp H B₀ M (Plane.leftAdj B₀ a)).val

theorem leftCoeff_tmul (a : B₀) (v : H) (n : B₀) :
    leftCoeff X a (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H v (a * n) := by
  rw [leftCoeff, coeffAmp_tmul]
  rfl

theorem rho_leftMul (a : B₀) (h : W) :
    rho X (leftMulC0 X a h) = (leftCoeff X a).comp (rho X h) := by
  refine rho_induction X (fun h => rho X (leftMulC0 X a h) = (leftCoeff X a).comp (rho X h)) ?_ ?_ ?_ h
  · exact isClosed_eq ((continuous_rho X).comp (leftMulC0 X a).continuous)
      (continuous_const.clm_comp (continuous_rho X))
  · intro f f' hf hf'
    rw [map_add, rho_add, hf, hf', rho_add, comp_add]
  · intro φ b
    have e : leftMulC0 X a (scalarCoefficientSection φ b) = scalarCoefficientSection φ (a * b) :=
      ZeroAtInftyContinuousMap.ext fun s => mul_smul_comm (φ s) a b
    rw [e]
    apply HilbertTensor.ext_tmul M H
    intro v n
    rw [comp_apply, rho_section_tmul, rho_section_tmul, leftCoeff_tmul, mul_assoc]

theorem evenPart_constElement (a : B₀) (f : sub X) :
    evenPart X (constElement X a f) = leftMulC0 X a (evenPart X f) :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [leftMulC0_apply, evenPart_apply]
    change (form X).re ((form X).ι a * f.1 (toPlane.symm s)) = a * evenPart X f s
    rw [(form X).re_mul, (form X).re_ι, (form X).im_ι, zero_mul, sub_zero, evenPart_apply]

theorem oddPart_constElement (a : B₀) (f : sub X) :
    oddPart X (constElement X a f) = leftMulC0 X a (oddPart X f) :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [leftMulC0_apply, oddPart_apply]
    change (form X).im ((form X).ι a * f.1 (toPlane.symm s)) = a * oddPart X f s
    rw [(form X).im_mul, (form X).re_ι, (form X).im_ι, zero_mul, add_zero, oddPart_apply]

theorem diracValue_constElement (a : B₀) (f : sub X) :
    diracValue X (constElement X a f) = (leftCoeff X a).comp (diracValue X f) := by
  unfold diracValue pairValue
  rw [evenPart_constElement, oddPart_constElement, rho_leftMul, rho_leftMul, comp_add]
  rfl

end Bost.KK.Bott11

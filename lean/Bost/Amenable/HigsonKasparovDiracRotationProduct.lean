module

public import Bost.Amenable.HigsonKasparovDiracRotation

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Join

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (c : OddCycle P.obj D)
  (e : c.target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD)
  (τ : ExtensionLift P H.module)

local notation "A" => P.obj.alg.carrier

local instance rotationProductOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance rotationProductStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance rotationProductPathOrder : PartialOrder D.path.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance rotationProductPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem profile_identity (r : I) :
    (((cosProfile r : ℝ)) : ℂ) ^ 2 + (((sinProfile r : ℝ)) : ℂ) ^ 2 = 1 := by
  have h : cosProfile r ^ 2 + sinProfile r ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  exact_mod_cast h

theorem cos4_zero : ((cosProfile * cosProfile) 1 : ℝ) = 0 := by
  rw [ContinuousMap.mul_apply, cosProfile_one, zero_mul]

theorem sin4_zero : ((sinProfile * sinProfile) 0 : ℝ) = 0 := by
  rw [ContinuousMap.mul_apply, sinProfile_zero, zero_mul]

theorem mixed12_one :
    ((cosProfile * cosProfile) * (cosProfile * sinProfile)) 1 = (0 : ℝ) := by
  rw [ContinuousMap.mul_apply, cos4_zero, zero_mul]

theorem mixed12'_one :
    ((cosProfile * sinProfile) * (sinProfile * sinProfile)) 1 = (0 : ℝ) := by
  rw [ContinuousMap.mul_apply, cosSin_one, zero_mul]

theorem mixed21_zero :
    ((sinProfile * cosProfile) * (cosProfile * cosProfile)) 0 = (0 : ℝ) := by
  rw [ContinuousMap.mul_apply, sinCos_zero, zero_mul]

theorem mixed21'_zero :
    ((sinProfile * sinProfile) * (sinProfile * cosProfile)) 0 = (0 : ℝ) := by
  rw [ContinuousMap.mul_apply, sin4_zero, zero_mul]

def rotationDefect (a b : A) :
    (joinModule H c.target).hilbert.V →L[ℂ] (joinModule H c.target).hilbert.V :=
  block11 H c.target ((cosProfile * cosProfile) * (cosProfile * cosProfile))
      ((liftOperator τ a).val.comp (liftOperator τ b).val - (liftOperator τ (a * b)).val) +
    block11 H c.target ((cosProfile * sinProfile) * (cosProfile * sinProfile))
      ((targetMap F hD c.target.module.hilbert e a).comp
          (sourceMap F hD c.target.module.hilbert e b) - (liftOperator τ (a * b)).val) +
    block12 H c.target ((cosProfile * cosProfile) * (cosProfile * sinProfile)) mixed12_one
      ((liftOperator τ a).val.comp (targetMap F hD c.target.module.hilbert e b) -
        targetMap F hD c.target.module.hilbert e (a * b)) +
    block12 H c.target ((cosProfile * sinProfile) * (sinProfile * sinProfile)) mixed12'_one
      ((targetMap F hD c.target.module.hilbert e a).comp (c.product b).val -
        targetMap F hD c.target.module.hilbert e (a * b)) +
    block21 H c.target ((sinProfile * cosProfile) * (cosProfile * cosProfile)) mixed21_zero
      ((sourceMap F hD c.target.module.hilbert e a).comp (liftOperator τ b).val -
        sourceMap F hD c.target.module.hilbert e (a * b)) +
    block21 H c.target ((sinProfile * sinProfile) * (sinProfile * cosProfile)) mixed21'_zero
      ((c.product a).val.comp (sourceMap F hD c.target.module.hilbert e b) -
        sourceMap F hD c.target.module.hilbert e (a * b)) +
    block22 H c.target ((sinProfile * cosProfile) * (sinProfile * cosProfile))
      ((sourceMap F hD c.target.module.hilbert e a).comp
          (targetMap F hD c.target.module.hilbert e b) - (c.product (a * b)).val) +
    block22 H c.target ((sinProfile * sinProfile) * (sinProfile * sinProfile))
      ((c.product a).val.comp (c.product b).val - (c.product (a * b)).val)

theorem rotationDefect_eq (a b : A) :
    (rotationEntry F hD c e τ a).comp (rotationEntry F hD c e τ b) -
      rotationEntry F hD c e τ (a * b) = rotationDefect F hD c e τ a b := by
  refine ContinuousLinearMap.ext fun f => join_ext H c.target _ _
    (ContinuousMap.ext fun r => ?_) (ContinuousMap.ext fun r => ?_)
  · have h1 : joinFirst H c.target
          (((rotationEntry F hD c e τ a).comp (rotationEntry F hD c e τ b) -
            rotationEntry F hD c e τ (a * b)) f) r =
        joinFirst H c.target (rotationEntry F hD c e τ a (rotationEntry F hD c e τ b f)) r -
          joinFirst H c.target (rotationEntry F hD c e τ (a * b) f) r := rfl
    have h2 : joinFirst H c.target (rotationDefect F hD c e τ a b f) r =
        ((((cosProfile * cosProfile) * (cosProfile * cosProfile)) r : ℝ) : ℂ) •
            ((liftOperator τ a).val ((liftOperator τ b).val (joinFirst H c.target f r)) -
              (liftOperator τ (a * b)).val (joinFirst H c.target f r)) +
          ((((cosProfile * sinProfile) * (cosProfile * sinProfile)) r : ℝ) : ℂ) •
            (targetMap F hD c.target.module.hilbert e a
                (sourceMap F hD c.target.module.hilbert e b (joinFirst H c.target f r)) -
              (liftOperator τ (a * b)).val (joinFirst H c.target f r)) +
          ((((cosProfile * cosProfile) * (cosProfile * sinProfile)) r : ℝ) : ℂ) •
            ((liftOperator τ a).val
                (targetMap F hD c.target.module.hilbert e b (joinSecond H c.target f r)) -
              targetMap F hD c.target.module.hilbert e (a * b) (joinSecond H c.target f r)) +
          ((((cosProfile * sinProfile) * (sinProfile * sinProfile)) r : ℝ) : ℂ) •
            (targetMap F hD c.target.module.hilbert e a
                ((c.product b).val (joinSecond H c.target f r)) -
              targetMap F hD c.target.module.hilbert e (a * b) (joinSecond H c.target f r)) := by
      change _ + _ + _ + _ + (0 : H.module.hilbert.V) + 0 + 0 + 0 = _
      rw [add_zero, add_zero, add_zero, add_zero]
      rfl
    rw [h1, h2]
    simp only [rotationEntry, rotationValue_first, rotationValue_second, map_add, map_smul,
      ContinuousMap.mul_apply, Complex.ofReal_mul]
    have hc := profile_identity r
    set x : ℂ := ((cosProfile r : ℝ) : ℂ) with hx
    set y : ℂ := ((sinProfile r : ℝ) : ℂ) with hy
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> first
      | ring1
      | linear_combination x ^ 2 * hc
      | linear_combination (-x ^ 2) * hc
      | linear_combination (x * y) * hc
  · have h1 : joinSecond H c.target
          (((rotationEntry F hD c e τ a).comp (rotationEntry F hD c e τ b) -
            rotationEntry F hD c e τ (a * b)) f) r =
        joinSecond H c.target (rotationEntry F hD c e τ a (rotationEntry F hD c e τ b f)) r -
          joinSecond H c.target (rotationEntry F hD c e τ (a * b) f) r := rfl
    have h2 : joinSecond H c.target (rotationDefect F hD c e τ a b f) r =
        ((((sinProfile * cosProfile) * (cosProfile * cosProfile)) r : ℝ) : ℂ) •
            (sourceMap F hD c.target.module.hilbert e a
                ((liftOperator τ b).val (joinFirst H c.target f r)) -
              sourceMap F hD c.target.module.hilbert e (a * b) (joinFirst H c.target f r)) +
          ((((sinProfile * sinProfile) * (sinProfile * cosProfile)) r : ℝ) : ℂ) •
            ((c.product a).val
                (sourceMap F hD c.target.module.hilbert e b (joinFirst H c.target f r)) -
              sourceMap F hD c.target.module.hilbert e (a * b) (joinFirst H c.target f r)) +
          ((((sinProfile * cosProfile) * (sinProfile * cosProfile)) r : ℝ) : ℂ) •
            (sourceMap F hD c.target.module.hilbert e a
                (targetMap F hD c.target.module.hilbert e b (joinSecond H c.target f r)) -
              (c.product (a * b)).val (joinSecond H c.target f r)) +
          ((((sinProfile * sinProfile) * (sinProfile * sinProfile)) r : ℝ) : ℂ) •
            ((c.product a).val ((c.product b).val (joinSecond H c.target f r)) -
              (c.product (a * b)).val (joinSecond H c.target f r)) := by
      change (0 : c.target.module.hilbert.V) + 0 + 0 + 0 + _ + _ + _ + _ = _
      rw [add_zero, add_zero, add_zero, zero_add]
      rfl
    rw [h1, h2]
    simp only [rotationEntry, rotationValue_first, rotationValue_second, map_add, map_smul,
      ContinuousMap.mul_apply, Complex.ofReal_mul]
    have hc := profile_identity r
    set x : ℂ := ((cosProfile r : ℝ) : ℂ) with hx
    set y : ℂ := ((sinProfile r : ℝ) : ℂ) with hy
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> first
      | ring1
      | linear_combination (y * x) * hc
      | linear_combination (-(y * x)) * hc
      | linear_combination y ^ 2 * hc

end Bost.Amenable.HigsonKasparov.ProperExtension

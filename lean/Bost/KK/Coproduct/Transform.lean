module

public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section

namespace Bost.KK.Coproduct

open Analytic Statement RealCStar

universe u v w w'


section Algebra

variable {R : Type*} [Ring R] (T : R)

def transform := (T+T) * Ring.inverse (1 + T*T)

variable (h : IsUnit (1 + T*T))

include h in
theorem transform_mul : transform T * (1 + T*T) = T + T := by
  rw [transform, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

include h in
theorem mul_transform : (1 + T*T) * transform T = T + T := by
  apply h.mul_right_cancel
  rw [mul_assoc, transform_mul T h]
  noncomm_ring

include h in
theorem transform_sub : transform T - T =
    (-(Ring.inverse (1 + T*T) * T)) * (T*T - 1) := by
  apply h.mul_left_cancel
  rw [mul_sub, mul_transform T h, ← mul_assoc, mul_neg, ← mul_assoc,
    Ring.mul_inverse_cancel _ h]
  noncomm_ring

include h in
theorem transform_odd {γ : R} (ho : γ*T = -(T*γ)) :
    γ * transform T = -(transform T * γ) := by
  have he : γ * (1 + T*T) = (1 + T*T) * γ := by
    rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, ho, neg_mul, mul_assoc, ho,
      mul_neg, neg_neg, mul_assoc]
  apply h.mul_right_cancel
  rw [mul_assoc, transform_mul T h, neg_mul, mul_assoc, he, ← mul_assoc,
    transform_mul T h, mul_add, add_mul, ho, neg_add]

variable [StarRing R] (hs : star T = T)

include h hs in
theorem transform_star : star (transform T) = transform T := by
  apply h.mul_left_cancel
  have h₁ := congrArg star (transform_mul T h)
  rw [star_mul, star_add, star_one, star_mul, hs, star_add, hs] at h₁
  rw [h₁, mul_transform T h]

include h hs in
theorem transform_defect : IsPos (1 - star (transform T) * transform T) := by
  let X := (1 - T*T) * Ring.inverse (1 + T*T)
  refine ⟨X, ?_⟩
  have hx : X * (1 + T*T) = 1 - T*T := by
    rw [show X = _ from rfl, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]
  have he : star (1 + T*T) = 1 + T*T := by rw [star_add, star_one, star_mul, hs]
  have he' : star (1 - T*T) = 1 - T*T := by rw [star_sub, star_one, star_mul, hs]
  apply h.mul_left_cancel
  apply h.mul_right_cancel
  rw [mul_sub, mul_one, sub_mul,
    ← mul_assoc (1+T*T) (star (transform T)), ← mul_assoc (1+T*T) (star X)]
  have hx' := congrArg star hx
  rw [star_mul, he, he'] at hx'
  rw [transform_star T h hs, mul_transform T h, mul_assoc (T+T), transform_mul T h,
    hx', mul_assoc (1 - T*T), hx]
  noncomm_ring

end Algebra

section Modules

variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {M : HilbertModule.{0,u,w} 𝕜 B}

theorem denominator_unit (T : M.adjointable) (hs : star T = T) : IsUnit (1 + T*T) := by
  have h := adjointable_isUnit_add_star_mul M T 1 one_pos
  rwa [map_one, hs] at h

theorem transform_norm (T : M.adjointable) (hs : star T = T) : ‖transform T‖ ≤ 1 := by
  have h := IsPos.norm_le (adjointable_isCStar M) (isPos_star_mul_self (transform T))
    (transform_defect T (denominator_unit T hs) hs)
  rw [CStarRing.norm_star_mul_self] at h
  have hn : ‖(1 : M.adjointable)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith

end Modules

end Bost.KK.Coproduct

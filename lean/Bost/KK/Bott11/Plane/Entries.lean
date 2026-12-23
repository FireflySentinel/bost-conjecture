module

public import Bost.KK.Bott11.Plane.Spinor
public import Bost.KK.Bott11.Plane.Reflection
public import Bost.KK.Bott11.Plane.Commutator
public import Bost.KK.Bott11.Plane.Identities

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

attribute [local irreducible] coord qCoord reflect

theorem coord_commutator_compact (j : Fin 2) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator (coord 𝕜 j * mulOp f - mulOp f * coord 𝕜 j : Op 𝕜) := by
  let g := complexFunction 𝕜 f
  have h (x : EucL2 𝕜) : (coord 𝕜 j * mulOp f - mulOp f * coord 𝕜 j) x =
      back 𝕜 ((diracCoord j * mulOp g - mulOp g * diracCoord j) (front 𝕜 x)) := by
    have he : front 𝕜 ((coord 𝕜 j * mulOp f - mulOp f * coord 𝕜 j) x) =
        (diracCoord j * mulOp g - mulOp g * diracCoord j) (front 𝕜 x) := by
      change front 𝕜 (coord 𝕜 j (mulOp f x) - mulOp f (coord 𝕜 j x)) = _
      rw [map_sub, coord_front, front_mulOp, front_mulOp, coord_front]
      rfl
    rw [← he, back_front]
  convert ((diracCoord_commutator_compact j g (complexFunction_vanishes 𝕜 f hf)).comp_clm
    (front 𝕜)).clm_comp (back 𝕜) using 1
  funext x
  exact h x

theorem reflect_square : reflect 𝕜 * reflect 𝕜 = 1 :=
  ContinuousLinearMap.ext fun x => reflect_reflect 𝕜 x

theorem reflect_mul_zero : reflect 𝕜 * coord 𝕜 0 = coord 𝕜 0 * reflect 𝕜 :=
  ContinuousLinearMap.ext fun x => reflect_coord_zero 𝕜 x

theorem reflect_mul_one : reflect 𝕜 * coord 𝕜 1 = -(coord 𝕜 1 * reflect 𝕜) :=
  ContinuousLinearMap.ext fun x => reflect_coord_one 𝕜 x

theorem reflect_mul_mulOp (f : Euc →ᵇ 𝕜) :
    reflect 𝕜 * mulOp f = mulOp (mirrored 𝕜 f) * reflect 𝕜 :=
  ContinuousLinearMap.ext fun x => reflect_mulOp 𝕜 f x

def lowerEntry : Op 𝕜 := coord 𝕜 0 + coord 𝕜 1 * reflect 𝕜

def upperEntry : Op 𝕜 := -coord 𝕜 0 + coord 𝕜 1 * reflect 𝕜

theorem coord_cross : coord 𝕜 0 * coord 𝕜 1 = coord 𝕜 1 * coord 𝕜 0 := (coord_commute 𝕜 0 1).eq

theorem star_second : star (coord 𝕜 1 * reflect 𝕜) = coord 𝕜 1 * reflect 𝕜 := by
  have h : star (coord 𝕜 1 * reflect 𝕜) = reflect 𝕜 * -coord 𝕜 1 :=
    (star_mul _ _).trans (by rw [reflect_star, coord_star])
  have h' : reflect 𝕜 * -coord 𝕜 1 = coord 𝕜 1 * reflect 𝕜 :=
    ContinuousLinearMap.ext fun x => by
      change reflect 𝕜 (-coord 𝕜 1 x) = coord 𝕜 1 (reflect 𝕜 x)
      rw [map_neg, reflect_coord_one, neg_neg]
  exact h.trans h'

theorem star_lowerEntry : star (lowerEntry 𝕜) = upperEntry 𝕜 := by
  have h : star (coord 𝕜 0 + coord 𝕜 1 * reflect 𝕜) =
      star (coord 𝕜 0) + star (coord 𝕜 1 * reflect 𝕜) := by
    simp only [star_eq_adjoint, map_add]
  rw [lowerEntry, upperEntry, h, coord_star, star_second]

theorem star_upperEntry : star (upperEntry 𝕜) = lowerEntry 𝕜 := by
  rw [← star_lowerEntry, star_star]

theorem squares_eq : -(coord 𝕜 0 * coord 𝕜 0) - coord 𝕜 1 * coord 𝕜 1 =
    1 - qCoord 𝕜 1 zero_lt_one := by
  rw [← coord_square_sum 𝕜, Fin.sum_univ_two]
  abel

theorem upper_mul_lower : upperEntry 𝕜 * lowerEntry 𝕜 = 1 - qCoord 𝕜 1 zero_lt_one :=
  (cross_identity (coord 𝕜 0) (coord 𝕜 0) (coord 𝕜 1) (reflect 𝕜) (reflect_square 𝕜)
    (reflect_mul_zero 𝕜) (reflect_mul_one 𝕜) (coord_cross 𝕜) (Or.inl rfl)).trans (squares_eq 𝕜)

theorem lower_mul_upper : lowerEntry 𝕜 * upperEntry 𝕜 = 1 - qCoord 𝕜 1 zero_lt_one := by
  have h := cross_identity (-coord 𝕜 0) (coord 𝕜 0) (coord 𝕜 1) (reflect 𝕜) (reflect_square 𝕜)
    (reflect_mul_zero 𝕜) (reflect_mul_one 𝕜) (coord_cross 𝕜) (Or.inr rfl)
  rw [neg_neg] at h
  exact h.trans (squares_eq 𝕜)

end Bost.KK.Bott11.Plane

module

public import Bost.Amenable.Asymptotic.RhoPath
public import Bost.Amenable.Asymptotic.SuspensionMorphism

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

def cubeReflect : openCube 1 ≃ₜ openCube 1 where
  toFun z := ⟨fun i => unitInterval.symm (z.val i), fun ⟨i, h⟩ => z.property ⟨i, by
    rcases h with h | h
    · exact Or.inr (unitInterval.symm_eq_zero.mp h)
    · exact Or.inl (unitInterval.symm_eq_one.mp h)⟩⟩
  invFun z := ⟨fun i => unitInterval.symm (z.val i), fun ⟨i, h⟩ => z.property ⟨i, by
    rcases h with h | h
    · exact Or.inr (unitInterval.symm_eq_zero.mp h)
    · exact Or.inl (unitInterval.symm_eq_one.mp h)⟩⟩
  left_inv z := Subtype.ext (funext fun i => unitInterval.symm_symm (z.val i))
  right_inv z := Subtype.ext (funext fun i => unitInterval.symm_symm (z.val i))
  continuous_toFun := (continuous_pi fun i => unitInterval.continuous_symm.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun i => unitInterval.continuous_symm.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

variable (A : Type*) [NonUnitalCStarAlgebra A]

def reflectHom : C₀(openCube 1, A) →⋆ₙₐ[ℂ] C₀(openCube 1, A) where
  toFun x := x.comp cubeReflect.toCocompactMap
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def reflectValues : C₀(openCube 1, C₀(openCube 1, A)) →⋆ₙₐ[ℂ]
    C₀(openCube 1, C₀(openCube 1, A)) where
  toFun x :=
    have h : Continuous (reflectHom A) := AddMonoidHomClass.continuous_of_bound _ 1 fun y =>
      (NonUnitalStarAlgHom.norm_apply_le _ y).trans_eq (one_mul _).symm
    ⟨⟨fun z => reflectHom A (x z), h.comp x.continuous⟩, by
      have h0 := h.tendsto 0
      rw [map_zero] at h0
      exact h0.comp (zero_at_infty x)⟩
  map_smul' c x := ZeroAtInftyContinuousMap.ext fun z => map_smul (reflectHom A) c (x z)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero (reflectHom A)
  map_add' x y := ZeroAtInftyContinuousMap.ext fun z => map_add (reflectHom A) (x z) (y z)
  map_mul' x y := ZeroAtInftyContinuousMap.ext fun z => map_mul (reflectHom A) (x z) (y z)
  map_star' x := ZeroAtInftyContinuousMap.ext fun z => map_star (reflectHom A) (x z)

theorem reflectValues_scalarCoefficientSection (f : C₀(openCube 1, ℂ)) (x : C₀(openCube 1, A)) :
    reflectValues A (scalarCoefficientSection f x) =
      scalarCoefficientSection f (reflectHom A x) :=
  ZeroAtInftyContinuousMap.ext fun z => map_smul (reflectHom A) (f z) x

theorem continuous_reflectValues : Continuous (reflectValues A) :=
  AddMonoidHomClass.continuous_of_bound (reflectValues A) 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le (reflectValues A) x).trans_eq (one_mul _).symm

theorem reflectHom_circleGenerator (a : A) :
    reflectHom A (scalarCoefficientSection circleGenerator a) =
      star (scalarCoefficientSection circleGenerator (star a)) := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  change circleGenerator (cubeReflect z) • a = star (circleGenerator z • star a)
  rw [star_smul, star_star]
  refine congrArg (· • a) ?_
  change Complex.exp (2 * Real.pi * Complex.I * (unitInterval.symm (z.val 0) : ℝ)) - 1 =
    star (Complex.exp (2 * Real.pi * Complex.I * (z.val 0 : ℝ)) - 1)
  rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj, unitInterval.coe_symm_eq]
  refine congrArg (· - 1) ?_
  have e : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((z.val 0 : ℝ) : ℂ)) =
      -(2 * Real.pi * Complex.I * ((z.val 0 : ℝ) : ℂ)) := by
    rw [map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      map_ofNat]
    ring
  rw [e, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, Complex.exp_sub,
    Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]

end Bost.Asymptotic

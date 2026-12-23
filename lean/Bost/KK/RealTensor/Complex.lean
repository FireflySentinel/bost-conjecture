module

public import Bost.KK.RealTensor.Unit
public import Bost.KK.Realify.Cycle
public import Bost.KK.Existence.RealComplexification

@[expose] public noncomputable section

open Complex
open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement Existence

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) {Y₁ : Obj.{u} ℂ PUnit.{1}} {Y₂ : Obj.{u} ℂ G}
  (R₁ : RealForm (realUnit.{u}).alg.carrier Y₁.alg.carrier)
  (R₂ : RealForm A.alg.carrier Y₂.alg.carrier)

def unitElement : (Realify.obj Y₁).alg.carrier := R₁.ι realOne

def imaginaryElement : (Realify.obj Y₁).alg.carrier := (I • R₁.ι realOne : Y₁.alg.carrier)

theorem unitElement_mul : unitElement R₁ * unitElement R₁ = unitElement R₁ := by
  change R₁.ι realOne * R₁.ι realOne = R₁.ι realOne
  rw [← map_mul]
  exact congrArg R₁.ι (ULift.down_injective (mul_one (1 : ℝ)))

theorem unit_mul_imaginary : unitElement R₁ * imaginaryElement R₁ = imaginaryElement R₁ := by
  change R₁.ι realOne * (I • R₁.ι realOne) = I • R₁.ι realOne
  rw [mul_smul_comm]
  exact congrArg (fun z : Y₁.alg.carrier => I • z) (unitElement_mul R₁)

theorem imaginary_mul_unit : imaginaryElement R₁ * unitElement R₁ = imaginaryElement R₁ := by
  change (I • R₁.ι realOne) * R₁.ι realOne = I • R₁.ι realOne
  rw [smul_mul_assoc]
  exact congrArg (fun z : Y₁.alg.carrier => I • z) (unitElement_mul R₁)

theorem imaginary_mul_imaginary :
    imaginaryElement R₁ * imaginaryElement R₁ = -unitElement R₁ := by
  change (I • R₁.ι realOne) * (I • R₁.ι realOne) = -R₁.ι realOne
  rw [smul_mul_smul_comm, I_mul_I, neg_one_smul]
  exact congrArg (fun z : Y₁.alg.carrier => -z) (unitElement_mul R₁)

theorem star_unitElement : star (unitElement R₁) = unitElement R₁ := by
  change star (R₁.ι realOne) = R₁.ι realOne
  rw [← map_star]
  exact congrArg R₁.ι (ULift.down_injective (star_one ℝ))

theorem star_imaginaryElement : star (imaginaryElement R₁) = -imaginaryElement R₁ := by
  change star (I • R₁.ι realOne) = -(I • R₁.ι realOne)
  rw [star_smul, Complex.star_def, conj_I, neg_smul]
  exact congrArg (fun z : Y₁.alg.carrier => -(I • z)) (star_unitElement R₁)

def complexNumber (z : (Realify.obj Y₁).alg.carrier) : ℂ :=
  ⟨ULift.down (R₁.re (show Y₁.alg.carrier from z)),
    ULift.down (R₁.im (show Y₁.alg.carrier from z))⟩

theorem realify_smul (r : ℝ) (x : (Realify.obj Y₁).alg.carrier) :
    (show Y₁.alg.carrier from r • x) = (r : ℂ) • (show Y₁.alg.carrier from x) := by
  let := Y₁.alg.realSpace
  have := Y₁.alg.realTower
  exact (algebraMap_smul ℂ r (show Y₁.alg.carrier from x)).symm

theorem complexNumber_decompose (z : (Realify.obj Y₁).alg.carrier) :
    z = (complexNumber R₁ z).re • unitElement R₁ +
      (complexNumber R₁ z).im • imaginaryElement R₁ := by
  have h₁ : R₁.re (show Y₁.alg.carrier from z) =
      (complexNumber R₁ z).re • realOne := realOne_smul _
  have h₂ : R₁.im (show Y₁.alg.carrier from z) =
      (complexNumber R₁ z).im • realOne := realOne_smul _
  have h : (show Y₁.alg.carrier from (complexNumber R₁ z).re • unitElement R₁ +
        (complexNumber R₁ z).im • imaginaryElement R₁) =
      ((complexNumber R₁ z).re : ℂ) • R₁.ι realOne +
        ((complexNumber R₁ z).im : ℂ) • (I • R₁.ι realOne) :=
    congrArg₂ (fun a b : Y₁.alg.carrier => a + b) (realify_smul _ _) (realify_smul _ _)
  change (show Y₁.alg.carrier from z) = show Y₁.alg.carrier from
    (complexNumber R₁ z).re • unitElement R₁ + (complexNumber R₁ z).im • imaginaryElement R₁
  rw [h]
  refine (R₁.decompose (show Y₁.alg.carrier from z)).symm.trans ?_
  rw [h₁, h₂, R₁.ι_smul, R₁.ι_smul, smul_comm I]

def imaginaryPart : Y₂.alg.carrier →⋆ₙₐ[ℝ] Product (Realify.obj Y₁) A where
  toFun w := tmul (unitElement R₁) (R₂.re w) + tmul (imaginaryElement R₁) (R₂.im w)
  map_smul' r w := by
    have h₁ : R₂.re (r • w) = r • R₂.re w := by
      have e : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
      rw [e, R₂.re_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
    have h₂ : R₂.im (r • w) = r • R₂.im w := by
      have e : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
      rw [e, R₂.im_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
    change tens _ _ (unitElement R₁ ⊗ₜ R₂.re (r • w)) +
        tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im (r • w)) =
      r • (tens _ _ (unitElement R₁ ⊗ₜ R₂.re w) + tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im w))
    rw [h₁, h₂, TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, map_smul,
      smul_add]
  map_zero' := by
    change tens _ _ (unitElement R₁ ⊗ₜ R₂.re 0) + tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im 0) = 0
    simp only [map_zero, TensorProduct.tmul_zero, add_zero]
  map_add' w z := by
    change tens _ _ (unitElement R₁ ⊗ₜ R₂.re (w + z)) +
        tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im (w + z)) =
      (tens _ _ (unitElement R₁ ⊗ₜ R₂.re w) + tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im w)) +
        (tens _ _ (unitElement R₁ ⊗ₜ R₂.re z) + tens _ _ (imaginaryElement R₁ ⊗ₜ R₂.im z))
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add]
    exact add_add_add_comm _ _ _ _
  map_mul' w z := by
    have hneg (a : A.alg.carrier) : tmul (-unitElement R₁) a = -tmul (unitElement R₁) a := by
      change tens _ _ ((-unitElement R₁) ⊗ₜ a) = -tens _ _ (unitElement R₁ ⊗ₜ a)
      rw [TensorProduct.neg_tmul, map_neg]
    have hsub (e : (Realify.obj Y₁).alg.carrier) (a b : A.alg.carrier) :
        tmul e (a - b) = tmul e a - tmul e b := by
      change tens _ _ (e ⊗ₜ (a - b)) = tens _ _ (e ⊗ₜ a) - tens _ _ (e ⊗ₜ b)
      rw [TensorProduct.tmul_sub, map_sub]
    have hadd (e : (Realify.obj Y₁).alg.carrier) (a b : A.alg.carrier) :
        tmul e (a + b) = tmul e a + tmul e b := by
      change tens _ _ (e ⊗ₜ (a + b)) = tens _ _ (e ⊗ₜ a) + tens _ _ (e ⊗ₜ b)
      rw [TensorProduct.tmul_add, map_add]
    rw [R₂.re_mul, R₂.im_mul, hsub, hadd, add_mul, mul_add, mul_add, tmul_mul, tmul_mul,
      tmul_mul, tmul_mul, unitElement_mul, unit_mul_imaginary, imaginary_mul_unit,
      imaginary_mul_imaginary, hneg]
    abel
  map_star' w := by
    have h₁ : tmul (-imaginaryElement R₁) (-star (R₂.im w)) =
        tmul (imaginaryElement R₁) (star (R₂.im w)) := by
      change tens _ _ ((-imaginaryElement R₁) ⊗ₜ (-star (R₂.im w))) =
        tens _ _ (imaginaryElement R₁ ⊗ₜ star (R₂.im w))
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    have h₂ : tmul (imaginaryElement R₁) (-star (R₂.im w)) =
        tmul (-imaginaryElement R₁) (star (R₂.im w)) := by
      change tens _ _ (imaginaryElement R₁ ⊗ₜ (-star (R₂.im w))) =
        tens _ _ ((-imaginaryElement R₁) ⊗ₜ star (R₂.im w))
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rw [star_add, star_tmul, star_tmul, star_unitElement, star_imaginaryElement, R₂.re_star,
      R₂.im_star, h₂]

theorem imaginaryPart_complex (z : (Realify.obj Y₁).alg.carrier) (a : A.alg.carrier) :
    imaginaryPart A R₁ R₂ (complexNumber R₁ z • R₂.ι a) = tmul z a := by
  have h : complexNumber R₁ z • R₂.ι a =
      R₂.ι ((complexNumber R₁ z).re • a) + I • R₂.ι ((complexNumber R₁ z).im • a) := by
    have h := R₂.smul_mk (complexNumber R₁ z) a 0
    rw [map_zero, smul_zero, add_zero, smul_zero, sub_zero, smul_zero, add_zero] at h
    exact h
  change tmul (unitElement R₁) (R₂.re _) + tmul (imaginaryElement R₁) (R₂.im _) = _
  rw [h, R₂.re_mk, R₂.im_mk]
  conv_rhs => rw [complexNumber_decompose R₁ z]
  change tens _ _ (unitElement R₁ ⊗ₜ ((complexNumber R₁ z).re • a)) +
      tens _ _ (imaginaryElement R₁ ⊗ₜ ((complexNumber R₁ z).im • a)) =
    tens _ _ (((complexNumber R₁ z).re • unitElement R₁ +
      (complexNumber R₁ z).im • imaginaryElement R₁) ⊗ₜ a)
  rw [TensorProduct.add_tmul, map_add, TensorProduct.smul_tmul, TensorProduct.smul_tmul]

end Bost.KK.RealTensor

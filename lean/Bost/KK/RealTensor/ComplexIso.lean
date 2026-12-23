module

public import Bost.KK.RealTensor.Complex
public import Bost.KK.RealTensor.ComplexPair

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

theorem complexNumber_mul (z w : (Realify.obj Y₁).alg.carrier) :
    complexNumber R₁ (z * w) = complexNumber R₁ z * complexNumber R₁ w := by
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re ((show Y₁.alg.carrier from z) * (show Y₁.alg.carrier from w))) =
      (complexNumber R₁ z * complexNumber R₁ w).re
    rw [R₁.re_mul, Complex.mul_re]
    exact ULift.sub_down.trans
      (congrArg₂ (fun a b : ℝ => a - b) ULift.mul_down ULift.mul_down)
  · change ULift.down (R₁.im ((show Y₁.alg.carrier from z) * (show Y₁.alg.carrier from w))) =
      (complexNumber R₁ z * complexNumber R₁ w).im
    rw [R₁.im_mul, Complex.mul_im]
    exact ULift.add_down.trans
      (congrArg₂ (fun a b : ℝ => a + b) ULift.mul_down ULift.mul_down)

theorem complexNumber_add (z w : (Realify.obj Y₁).alg.carrier) :
    complexNumber R₁ (z + w) = complexNumber R₁ z + complexNumber R₁ w := by
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re ((show Y₁.alg.carrier from z) + (show Y₁.alg.carrier from w))) =
      (complexNumber R₁ z + complexNumber R₁ w).re
    rw [map_add]
    rfl
  · change ULift.down (R₁.im ((show Y₁.alg.carrier from z) + (show Y₁.alg.carrier from w))) =
      (complexNumber R₁ z + complexNumber R₁ w).im
    rw [map_add]
    rfl

theorem complexNumber_smul (r : ℝ) (z : (Realify.obj Y₁).alg.carrier) :
    complexNumber R₁ (r • z) = r • complexNumber R₁ z := by
  have h : (show Y₁.alg.carrier from r • z) = (r : ℂ) • (show Y₁.alg.carrier from z) :=
    realify_smul r z
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re (show Y₁.alg.carrier from r • z)) = (r • complexNumber R₁ z).re
    rw [h, R₁.re_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, Complex.smul_re]
    exact ULift.smul_down _ _
  · change ULift.down (R₁.im (show Y₁.alg.carrier from r • z)) = (r • complexNumber R₁ z).im
    rw [h, R₁.im_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add, Complex.smul_im]
    exact ULift.smul_down _ _

theorem complexNumber_star (z : (Realify.obj Y₁).alg.carrier) :
    complexNumber R₁ (star z) = star (complexNumber R₁ z) := by
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re (star (show Y₁.alg.carrier from z))) =
      (star (complexNumber R₁ z)).re
    rw [R₁.re_star]
    rfl
  · change ULift.down (R₁.im (star (show Y₁.alg.carrier from z))) =
      (star (complexNumber R₁ z)).im
    rw [R₁.im_star]
    rfl

theorem complexNumber_unit : complexNumber R₁ (unitElement R₁) = 1 := by
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re (R₁.ι realOne)) = 1
    rw [R₁.re_ι]
  · change ULift.down (R₁.im (R₁.ι realOne)) = 0
    rw [R₁.im_ι]
    rfl

theorem complexNumber_imaginary : complexNumber R₁ (imaginaryElement R₁) = I := by
  refine Complex.ext ?_ ?_
  · change ULift.down (R₁.re (I • R₁.ι realOne)) = 0
    rw [R₁.re_I]
    rfl
  · change ULift.down (R₁.im (I • R₁.ι realOne)) = 1
    rw [R₁.im_I]

theorem imaginaryPart_norm (w : Y₂.alg.carrier) : ‖imaginaryPart A R₁ R₂ w‖ = ‖w‖ := by
  refine le_antisymm ?_ ?_
  · exact RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _) (imaginaryPart A R₁ R₂) w
  · let C := Unitization ℂ Y₂.alg.carrier
    let inr : Y₂.alg.carrier →⋆ₙₐ[ℂ] C := Unitization.inrNonUnitalStarAlgHom ℂ _
    let n : (Realify.obj Y₁).alg.carrier →ₗ[ℝ] ℂ :=
      { toFun := complexNumber R₁
        map_add' := complexNumber_add R₁
        map_smul' := complexNumber_smul R₁ }
    refine norm_le_complexPair (K := (Realify.obj Y₁).alg.carrier) (A := A.alg.carrier) n
      (complexNumber_mul R₁) (complexNumber_star R₁) R₂.ι inr
      (fun e => Unitization.norm_inr (𝕜 := ℂ) e) (unitElement R₁) (imaginaryElement R₁)
      (R₂.re w) (R₂.im w) w ?_
    change algebraMap ℂ C (complexNumber R₁ (unitElement R₁)) * inr (R₂.ι (R₂.re w)) +
      algebraMap ℂ C (complexNumber R₁ (imaginaryElement R₁)) * inr (R₂.ι (R₂.im w)) = inr w
    rw [complexNumber_unit, complexNumber_imaginary, map_one, one_mul, ← Algebra.smul_def,
      ← map_smul inr, ← map_add, R₂.decompose]

theorem imaginaryPart_bijective : Function.Bijective (imaginaryPart A R₁ R₂) := by
  have h : Isometry (imaginaryPart A R₁ R₂) :=
    AddMonoidHomClass.isometry_of_norm (imaginaryPart A R₁ R₂) (imaginaryPart_norm A R₁ R₂)
  refine ⟨h.injective, fun z => ?_⟩
  refine denseRange_tens.induction_on (p := fun z => z ∈ Set.range (imaginaryPart A R₁ R₂)) z
    h.isClosedEmbedding.isClosed_range fun t => ?_
  induction t with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | tmul z a =>
    exact ⟨complexNumber R₁ z • R₂.ι a, imaginaryPart_complex A R₁ R₂ z a⟩

end Bost.KK.RealTensor

module

public import Bost.KK.Bott11.ProductAlpha
public import Bost.KK.Bott11.Osc.Graph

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

section Multiply

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def mulC0 (b : Plane.Euc →ᵇ ℝ) : C₀(Plane.Euc, V) →L[ℝ] C₀(Plane.Euc, V) :=
  Suspension.fieldCLM (𝕜 := ℝ) (Y := Plane.Euc) (V := V) (W := V)
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s => b s • ContinuousLinearMap.id ℝ V) (b.continuous.smul continuous_const) ‖b‖
      (fun s => by
        rw [norm_smul]
        exact (mul_le_mul (b.norm_coe_le_norm s) ContinuousLinearMap.norm_id_le (norm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_one _)))

theorem mulC0_apply (b : Plane.Euc →ᵇ ℝ) (h : C₀(Plane.Euc, V)) (s : Plane.Euc) :
    mulC0 b h s = b s • h s := rfl

end Multiply

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "N" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance productMultiplierFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productMultiplierStar : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

attribute [local irreducible] rho flipOp diracValue

theorem rho_mulC0 (b : Plane.Euc →ᵇ ℝ) (h : W) :
    rho X (mulC0 b h) = (amp2 X (Plane.rep ℝ b)).val * rho X h := by
  refine rho_induction X (fun h => rho X (mulC0 b h) = (amp2 X (Plane.rep ℝ b)).val * rho X h) ?_ ?_ ?_ h
  · exact isClosed_eq ((continuous_rho X).comp (mulC0 b).continuous)
      (continuous_const.mul (continuous_rho X))
  · intro f f' hf hf'
    rw [map_add, rho_add, hf, hf', rho_add, mul_add]
  · intro φ c
    have e : mulC0 b (scalarCoefficientSection φ c) = scalarCoefficientSection (mulC0 b φ) c :=
      ZeroAtInftyContinuousMap.ext fun s => by
        change b s • (φ s • c) = (b s • φ s) • c
        rw [smul_eq_mul, mul_smul]
    have hb : (mulC0 b φ).toBCF = b * φ.toBCF := by
      ext s
      rfl
    have hm : Plane.rep ℝ (b * φ.toBCF) = Plane.rep ℝ b * Plane.rep ℝ φ.toBCF :=
      map_mul (Plane.repHom ℝ) b φ.toBCF
    rw [e]
    apply HilbertTensor.ext_tmul M H
    intro v n
    change rho X (scalarCoefficientSection (mulC0 b φ) c) (HilbertTensor.tmul M H v n) =
      (amp2 X (Plane.rep ℝ b)).val (rho X (scalarCoefficientSection φ c) (HilbertTensor.tmul M H v n))
    rw [rho_section_tmul, rho_section_tmul, amp2_tmul, hb, hm]
    rfl

theorem toPlane_symm_fst (s : Plane.Euc) : (toPlane.symm s).1 = s 0 := by
  rw [← toPlane_zero, toPlane.apply_symm_apply]

theorem toPlane_symm_snd (s : Plane.Euc) : (toPlane.symm s).2 = s 1 := by
  rw [← toPlane_one, toPlane.apply_symm_apply]

theorem bottFunction_re (s : Plane.Euc) : (bottFunction.toFun (toPlane.symm s)).re = Osc.reMul s := by
  change ((Real.sqrt (radial (toPlane.symm s)) : ℂ) * coordinate (toPlane.symm s)).re =
    s 0 * Real.sqrt ((1 + s 0 ^ 2 + s 1 ^ 2)⁻¹)
  simp [coordinate, radial, Complex.mul_re, toPlane_symm_fst, toPlane_symm_snd, mul_comm]

theorem bottFunction_im (s : Plane.Euc) : (bottFunction.toFun (toPlane.symm s)).im = Osc.imMul s := by
  change ((Real.sqrt (radial (toPlane.symm s)) : ℂ) * coordinate (toPlane.symm s)).im =
    s 1 * Real.sqrt ((1 + s 0 ^ 2 + s 1 ^ 2)⁻¹)
  simp [coordinate, radial, Complex.mul_im, toPlane_symm_fst, toPlane_symm_snd, mul_comm]

theorem diracValue_mulElement (m : Multiplier) (p q : Plane.Euc →ᵇ ℝ)
    (hp : ∀ s, (m.toFun (toPlane.symm s)).re = p s) (hq : ∀ s, (m.toFun (toPlane.symm s)).im = q s)
    (f : sub X) :
    diracValue X (mulElement X m f) =
      ((amp2 X (Plane.rep ℝ p)).val + (amp2 X (Plane.rep ℝ q)).val * flipOp X) *
        diracValue X f := by
  have he : evenPart X (mulElement X m f) = mulC0 p (evenPart X f) - mulC0 q (oddPart X f) :=
    ZeroAtInftyContinuousMap.ext fun s => by
      change evenPart X (mulElement X m f) s = p s • evenPart X f s - q s • oddPart X f s
      rw [evenPart_apply, evenPart_apply, oddPart_apply, ← hp, ← hq]
      exact (form X).re_smul _ _
  have ho : oddPart X (mulElement X m f) = mulC0 q (evenPart X f) + mulC0 p (oddPart X f) :=
    ZeroAtInftyContinuousMap.ext fun s => by
      change oddPart X (mulElement X m f) s = q s • evenPart X f s + p s • oddPart X f s
      rw [oddPart_apply, evenPart_apply, oddPart_apply, ← hp, ← hq]
      exact (form X).im_smul _ _
  have h₁ : flipOp X * rho X (evenPart X f) = rho X (evenPart X f) * flipOp X := by
    rw [flip_rho, mirror_evenPart]
  have h₂ : flipOp X * rho X (oddPart X f) = -(rho X (oddPart X f) * flipOp X) := by
    rw [flip_rho, mirror_oddPart, rho_neg, neg_mul]
  unfold diracValue pairValue
  rw [he, ho, rho_sub, rho_add, rho_mulC0, rho_mulC0, rho_mulC0, rho_mulC0]
  have key : ∀ (A B E O S : (N).V →L[ℝ] (N).V), S * S = 1 → S * E = E * S → S * O = -(O * S) →
      A * E - B * O + (B * E + A * O) * S = (A + B * S) * (E + O * S) := by
    intro A B E O S hS hE hO
    have h3 : B * S * (O * S) = -(B * O) := by
      rw [mul_assoc, ← mul_assoc S, hO, neg_mul, mul_assoc, hS, mul_one, mul_neg]
    have h4 : B * S * E = B * E * S := by rw [mul_assoc, hE, ← mul_assoc]
    rw [add_mul (B * E), mul_add, add_mul, add_mul, h3, h4, ← mul_assoc A O]
    abel
  exact key _ _ _ _ _ (flip_flip X) h₁ h₂

theorem diracValue_bott (f : sub X) :
    diracValue X (mulElement X bottFunction f) =
      ((amp2 X (Plane.rep ℝ Osc.reMul)).val + (amp2 X (Plane.rep ℝ Osc.imMul)).val * flipOp X) *
        diracValue X f :=
  diracValue_mulElement X bottFunction Osc.reMul Osc.imMul bottFunction_re bottFunction_im f

theorem diracValue_bott_conjugate (f : sub X) :
    diracValue X (mulElement X bottFunction.conjugate f) =
      ((amp2 X (Plane.rep ℝ Osc.reMul)).val - (amp2 X (Plane.rep ℝ Osc.imMul)).val * flipOp X) *
        diracValue X f := by
  have h := diracValue_mulElement X bottFunction.conjugate Osc.reMul (-Osc.imMul)
    (fun s => (bottFunction_re s)) (fun s => by
      change -(bottFunction.toFun (toPlane.symm s)).im = -Osc.imMul s
      rw [bottFunction_im]) f
  have hn : Plane.rep ℝ (-Osc.imMul) = -Plane.rep ℝ Osc.imMul := map_neg (Plane.repHom ℝ) Osc.imMul
  have ha : (amp2 X (Plane.rep ℝ (-Osc.imMul))).val = -(amp2 X (Plane.rep ℝ Osc.imMul)).val := by
    rw [hn]
    exact congrArg Subtype.val (map_neg (scalarAmpCLM' H B₀ M) _)
  rw [h, ha, neg_mul, ← sub_eq_add_neg]

end Bost.KK.Bott11

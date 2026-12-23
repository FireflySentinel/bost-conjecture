module

public import Bost.Criterion.Haar.Plain

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

def multiplyUnitary (g : G) (a : K) : K :=
  ⟨a.val * unitaryAdj V X g,(M).mul_adjointable_mem_compact (unitaryAdj V X g) a.property⟩

theorem multiplyUnitary_le (g : G) (a : K) : ‖multiplyUnitary V X g a‖ ≤ ‖a‖ :=
  (norm_mul_le a.val (unitaryAdj V X g)).trans
    ((mul_le_of_le_one_right (norm_nonneg a.val) (unitaryAdj_le V X g)))

theorem multiplyUnitary_inv (g h : G) (hg : g*h = 1) (a : K) :
    multiplyUnitary V X h (multiplyUnitary V X g a) = a := by
  apply Subtype.ext
  apply Subtype.ext
  change a.val.val * (R) g * (R) h = a.val.val
  rw [mul_assoc,← unitary_mul,hg,unitary_one,mul_one]

def innerIso (g : G) : K ≃ₗᵢ[𝕜] K where
  toLinearEquiv :=
    { toFun := multiplyUnitary V X g
      invFun := multiplyUnitary V X g⁻¹
      left_inv := multiplyUnitary_inv V X g g⁻¹ (mul_inv_cancel g)
      right_inv := multiplyUnitary_inv V X g⁻¹ g (inv_mul_cancel g)
      map_add' a b := Subtype.ext (add_mul a.val b.val (unitaryAdj V X g))
      map_smul' r a := Subtype.ext (smul_mul_assoc r a.val (unitaryAdj V X g)) }
  norm_map' a := le_antisymm (multiplyUnitary_le V X g a)
    ((congrArg norm (multiplyUnitary_inv V X g g⁻¹ (mul_inv_cancel g) a)).symm.le.trans
      (multiplyUnitary_le V X g⁻¹ (multiplyUnitary V X g a)))

variable [IsTopologicalGroup G]

theorem continuous_innerIso : Continuous fun z : G × K => innerIso V X z.1 z.2 := by
  apply continuous_prod_of_dense_continuous_lipschitzWith' _ 1 dense_univ
    (fun g => (innerIso V X g).isometry.lipschitzWith)
  intro a _
  have hc (y : (M).V) : Continuous fun g => (star (unitaryAdj V X g)).val y := by
    simp only [unitaryAdj_star]
    exact (unitary_continuous V X y).comp continuous_inv
  have ht := (M).continuous_compact_mul_right (unitaryAdj V X) zero_le_one (unitaryAdj_le V X)
    hc a.property
  exact (ht.subtype_mk (fun g => (a.val * unitaryAdj V X g).property)).subtype_mk
    (fun g => (multiplyUnitary V X g a).property)

theorem continuous_inv_first {W : Type*} [TopologicalSpace W] {f : G × W → W}
    (h : Continuous f) : Continuous fun z : G × W => f (z.1⁻¹,z.2) :=
  h.comp (continuous_fst.inv.prodMk continuous_snd)

omit [IsTopologicalGroup G] in
theorem inner_product (g h : G) (a b : K) :
    innerIso V X (g*h) (a * compactAction (E) g b) =
      innerIso V X g a * plainAction V X g (innerIso V X h b) := by
  apply Subtype.ext
  apply Subtype.ext
  change (a.val.val * ((S) g * b.val.val * (S) g⁻¹)) * (R) (g*h) =
    (a.val.val * (R) g) * ((P) g * (b.val.val * (R) h) * (P) g⁻¹)
  simp only [← mul_assoc]
  rw [mul_assoc _ ((S) g⁻¹) _, unitary_right, mul_assoc a.val.val ((R) g) _, unitary_left]
  simp only [mul_assoc]

def innerUntwisting : CoefficientUntwisting (compactAction (E))
    (plainAction V X) where
  transform := innerIso V X
  continuous_apply := continuous_innerIso V X
  continuous_symm := by
    have h := continuous_inv_first (continuous_innerIso V X)
    exact h
  product := inner_product V X

end Bost.Criterion.Haar

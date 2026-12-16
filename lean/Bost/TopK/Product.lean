import Bost.TopK.Relative
import Bost.Spec.Structure

/-! # Exterior multiplication by the scalar Bott projection -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

def product (v : Euclid (B 𝕜)) (p : Proj A ι) : Matrix (Next 𝕜 ι) (Next 𝕜 ι) A :=
  skron p.val (bottE 𝕜 (coord 𝕜 v)) + skron (1-p.val) (bottE0 𝕜)

theorem product_idem (v : Euclid (B 𝕜)) (p : Proj A ι) :
    product v p * product v p = product v p := by
  have h₁ : p.val * (1-p.val) = 0 := by rw [mul_sub,mul_one,p.property,sub_self]
  have h₂ : (1-p.val) * p.val = 0 := by rw [sub_mul,one_mul,p.property,sub_self]
  simp only [product,mul_add,add_mul,skron_mul,p.property,comp_idem p.property,h₁,h₂,
    bottE_idem,bottE0_idem,skron_zero,add_zero,zero_add]

theorem product_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p : Proj A ι) :
    product v p = skron 1 (bottE0 𝕜) := by
  rw [product,bottE_eq_of_large 𝕜 _ (large_coord (by linarith)),← skron_add,add_sub_cancel]

theorem continuous_product {p : Z → Proj A ι} {v : Z → Euclid (B 𝕜)}
    (hp : Continuous p) (hv : Continuous v) : Continuous fun z => product (v z) (p z) := by
  refine continuous_matrix fun x y => ?_
  have h₁ := hp.subtype_val.matrix_elem x.1 y.1
  have h₂ := ((continuous_bottE 𝕜).comp ((coord 𝕜).continuous.comp hv)).matrix_elem x.2 y.2
  have h₃ : Continuous fun z => (1 - (p z).val) x.1 y.1 :=
    (continuous_const.sub hp.subtype_val).matrix_elem x.1 y.1
  exact (h₂.smul h₁).add (h₃.const_smul (bottE0 𝕜 x.2 y.2))

/-- Exterior product of the virtual projection [p] − [reference] with the Bott class. -/
def bott (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι) :=
  ⟨difference (product v p) (product v (reference A ι)),
    difference_idem (product_idem _ _) (product_idem _ _)⟩

theorem continuous_bott {p : Z → Proj A ι} {v : Z → Euclid (B 𝕜)}
    (hp : Continuous p) (hv : Continuous v) : Continuous fun z => bott (v z) (p z) :=
  (continuous_difference (continuous_product hp hv) (continuous_product continuous_const hv)).subtype_mk _

theorem bott_ref (v : Euclid (B 𝕜)) :
    bott v (reference A ι) = reference A (Next 𝕜 ι) :=
  Subtype.ext (difference_self (product_idem _ _))

theorem bott_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p : Proj A ι) :
    bott v p = reference A (Next 𝕜 ι) := by
  apply Subtype.ext
  have h : product v p = product v (reference A ι) :=
    (product_outer hv p).trans (product_outer hv _).symm
  change difference (product v p) _ = _
  rw [h]
  exact difference_self (product_idem _ _)

end Bost.TopK

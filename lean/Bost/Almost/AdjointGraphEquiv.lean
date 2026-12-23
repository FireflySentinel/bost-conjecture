module

public import Bost.Almost.AdjointGraphTransport

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
    (S : E ≃L[ℂ] E) (T : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S y+T x) ∈ d.graph)

include hd h in
def adjointGraphTriangularEquiv : d†.graph ≃L[ℂ] d†.graph := by
  let f := adjointGraphTriangular hd S.toContinuousLinearMap T (fun x y => (h x y).mp)
  let g := adjointGraphTriangular hd S.symm.toContinuousLinearMap (inverseTriangularDefect S T) (inverseTriangular_mem S T h)
  let U := star S.toContinuousLinearMap
  let V := star S.symm.toContinuousLinearMap
  let B := star T
  let C := star (inverseTriangularDefect S T)
  have hUV : U*V=1 := by
    change star S.toContinuousLinearMap*star S.symm.toContinuousLinearMap=1
    rw [← star_mul,show S.symm.toContinuousLinearMap*S.toContinuousLinearMap=1 from ContinuousLinearMap.ext fun x => S.symm_apply_apply x,star_one]
  have hVU : V*U=1 := by
    change star S.symm.toContinuousLinearMap*star S.toContinuousLinearMap=1
    rw [← star_mul,show S.toContinuousLinearMap*S.symm.toContinuousLinearMap=1 from ContinuousLinearMap.ext fun x => S.apply_symm_apply x,star_one]
  have hC : C= -(V*B*V) := by
    change star (inverseTriangularDefect S T)= _
    rw [inverseTriangularDefect,star_neg,star_mul,star_mul]
    change -(V*(B*V))=-(V*B*V)
    rw [mul_assoc]
  have hcross₁ : V*B+C*U=0 := by
    rw [hC,neg_mul,mul_assoc _ V U,hVU,mul_one,add_neg_cancel]
  have hcross₂ : U*C+B*V=0 := by
    rw [hC,mul_neg,← mul_assoc U (V*B) V,← mul_assoc U V B,hUV,one_mul,neg_add_cancel]
  refine ContinuousLinearEquiv.equivOfInverse f g ?_ ?_
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · change (V*U) x.val.1=x.val.1
      rw [hVU,_root_.one_apply_eq_self]
    · change V (U x.val.2-B x.val.1)-C (U x.val.1)=x.val.2
      rw [_root_.map_sub,← mul_apply_eq_comp,← mul_apply_eq_comp,← mul_apply_eq_comp,hVU,_root_.one_apply_eq_self,sub_sub,← _root_.add_apply,hcross₁,_root_.zero_apply,sub_zero]
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · change (U*V) x.val.1=x.val.1
      rw [hUV,_root_.one_apply_eq_self]
    · change U (V x.val.2-C x.val.1)-B (V x.val.1)=x.val.2
      rw [_root_.map_sub,← mul_apply_eq_comp,← mul_apply_eq_comp,← mul_apply_eq_comp,hUV,_root_.one_apply_eq_self,sub_sub,← _root_.add_apply,hcross₂,_root_.zero_apply,sub_zero]

@[simp] theorem adjointGraphTriangularEquiv_apply (x : d†.graph) :
    (adjointGraphTriangularEquiv hd S T h x).val=(star S.toContinuousLinearMap x.val.1,star S.toContinuousLinearMap x.val.2-star T x.val.1) := rfl

@[simp] theorem adjointGraphTriangularEquiv_symm_apply (x : d†.graph) :
    ((adjointGraphTriangularEquiv hd S T h).symm x).val=(star S.symm.toContinuousLinearMap x.val.1,
      star S.symm.toContinuousLinearMap x.val.2-star (inverseTriangularDefect S T) x.val.1) := rfl

end Bost.Lafforgue.Dirac

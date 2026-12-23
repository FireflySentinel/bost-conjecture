module

public import Bost.Almost.DiracGraphTransport

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d e : E →ₗ.[ℂ] E} (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)

def dualContinuousEquiv : E ≃L[ℂ] E := ContinuousLinearEquiv.equivOfInverse (star S.symm.toContinuousLinearMap) (star S.toContinuousLinearMap)
  (fun x => by
    change (star S.toContinuousLinearMap*star S.symm.toContinuousLinearMap) x=x
    rw [← star_mul,show S.symm.toContinuousLinearMap*S.toContinuousLinearMap=1 from ContinuousLinearMap.ext fun x => S.symm_apply_apply x,star_one,_root_.one_apply_eq_self])
  (fun x => by
    change (star S.symm.toContinuousLinearMap*star S.toContinuousLinearMap) x=x
    rw [← star_mul,show S.toContinuousLinearMap*S.symm.toContinuousLinearMap=1 from ContinuousLinearMap.ext fun x => S.apply_symm_apply x,star_one,_root_.one_apply_eq_self])

theorem dualContinuousEquiv_inner (x y : E) : ⟪S x,dualContinuousEquiv S y⟫_ℂ=⟪x,y⟫_ℂ := by
  change ⟪S x,star S.symm.toContinuousLinearMap y⟫_ℂ=⟪x,y⟫_ℂ
  rw [star_eq_adjoint,adjoint_inner_right]
  exact congrArg (fun z => ⟪z,y⟫_ℂ) (S.symm_apply_apply x)

variable (hd : Dense (d.domain : Set E)) (he : Dense (e.domain : Set E))

include hd he h in
theorem correctedAdjointGraph_mem (x y : E) : (x,y) ∈ d†.graph ↔
    (dualContinuousEquiv S x,dualContinuousEquiv S (y+star B x)) ∈ e†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff,adjoint_graph_eq_graph_adjoint he,Submodule.mem_adjoint_iff]
  constructor
  · intro h₀ a b hab
    let v := S.symm a
    let w := S.symm b-B v
    have hvw : (v,w) ∈ d.graph := correctedGraph_inverse_mem S B h a b hab
    have h₁ := h₀ v w hvw
    have ha : S v=a := S.apply_symm_apply a
    have hb : S (w+B v)=b := by dsimp only [w]; rw [sub_add_cancel,S.apply_symm_apply]
    rw [← ha,← hb,dualContinuousEquiv_inner,dualContinuousEquiv_inner,inner_add_left,inner_add_right,star_eq_adjoint,adjoint_inner_right]
    linear_combination h₁
  · intro h₀ a b hab
    have h₁ := h₀ _ _ ((h a b).mp hab)
    rw [dualContinuousEquiv_inner,dualContinuousEquiv_inner,inner_add_left,inner_add_right,star_eq_adjoint,adjoint_inner_right] at h₁
    linear_combination h₁

include hd he h in
def correctedAdjointGraphIso : d†.graph ≃L[ℂ] e†.graph :=
  correctedGraphIso (dualContinuousEquiv S) (star B) (correctedAdjointGraph_mem S B h hd he)

end Bost.Lafforgue.Dirac

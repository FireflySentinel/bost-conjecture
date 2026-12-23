module

public import Bost.Lafforgue.Dirac.Unbounded
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d e : E →ₗ.[ℂ] E} (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)

omit [CompleteSpace E] in
include h in
theorem correctedGraph_inverse_mem (x y : E) (hx : (x,y) ∈ e.graph) :
    (S.symm x,S.symm y-B (S.symm x)) ∈ d.graph := by
  apply (h _ _).mpr
  rw [sub_add_cancel,S.apply_symm_apply,S.apply_symm_apply]
  exact hx

include h in
def correctedGraphIso : d.graph ≃L[ℂ] e.graph := by
  let f := (S.toContinuousLinearMap.comp (fst ℂ E E)).prod
    (S.toContinuousLinearMap.comp (snd ℂ E E+B.comp (fst ℂ E E)))
  let g := (S.symm.toContinuousLinearMap.comp (fst ℂ E E)).prod
    ((S.symm.toContinuousLinearMap.comp (snd ℂ E E))-B.comp (S.symm.toContinuousLinearMap.comp (fst ℂ E E)))
  have hf (x : d.graph) : f x.val ∈ e.graph := (h _ _).mp x.property
  have hg (x : e.graph) : g x.val ∈ d.graph := correctedGraph_inverse_mem S B h _ _ x.property
  refine ContinuousLinearEquiv.equivOfInverse ((f.comp d.graph.subtypeL).codRestrict _ hf)
    ((g.comp e.graph.subtypeL).codRestrict _ hg) ?_ ?_
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact S.symm_apply_apply x.val.1
    · change S.symm (S (x.val.2+B x.val.1))-B (S.symm (S x.val.1))=x.val.2
      rw [S.symm_apply_apply,S.symm_apply_apply,add_sub_cancel_right]
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact S.apply_symm_apply x.val.1
    · change S (S.symm x.val.2-B (S.symm x.val.1)+B (S.symm x.val.1))=x.val.2
      rw [sub_add_cancel,S.apply_symm_apply]

omit [CompleteSpace E] in
@[simp] theorem correctedGraphIso_apply (x : d.graph) : (correctedGraphIso S B h x).val=(S x.val.1,S (x.val.2+B x.val.1)) := rfl

omit [CompleteSpace E] in
@[simp] theorem correctedGraphIso_symm_apply (x : e.graph) : ((correctedGraphIso S B h).symm x).val=
    (S.symm x.val.1,S.symm x.val.2-B (S.symm x.val.1)) := rfl

end Bost.Lafforgue.Dirac

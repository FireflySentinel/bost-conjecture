module

public import Bost.Almost.UntwistedDirac

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))

section Member

variable (S T : E →L[ℂ] E) (h : ∀ x y : E, (x,y) ∈ d.graph → (S x,S y+T x) ∈ d.graph)

include hd h in
theorem adjointGraph_triangular_mem {x y : E} (hx : (x,y) ∈ d†.graph) :
    (star S x,star S y-star T x) ∈ d†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff] at hx ⊢
  intro a b hab
  have he := hx _ _ (h a b hab)
  change ⟪S b+T a,x⟫_ℂ-⟪S a,y⟫_ℂ=0 at he
  change ⟪b,star S x⟫_ℂ-⟪a,star S y-star T x⟫_ℂ=0
  simp only [inner_add_left] at he
  simp only [inner_sub_right,star_eq_adjoint,adjoint_inner_right]
  linear_combination he

include hd h in
def adjointGraphTriangular : d†.graph →L[ℂ] d†.graph :=
  ((((star S).comp (fst ℂ E E)).prod ((star S).comp (snd ℂ E E)-(star T).comp (fst ℂ E E))).comp d†.graph.subtypeL).codRestrict d†.graph
    (fun x => adjointGraph_triangular_mem hd S T h x.property)

@[simp] theorem adjointGraphTriangular_apply (x : d†.graph) :
    (adjointGraphTriangular hd S T h x).val=(star S x.val.1,star S x.val.2-star T x.val.1) := rfl

end Member

section Inverse

variable (S : E ≃L[ℂ] E) (T : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S y+T x) ∈ d.graph)

def inverseTriangularDefect : E →L[ℂ] E := -(S.symm.toContinuousLinearMap*T*S.symm.toContinuousLinearMap)

omit [CompleteSpace E] in
include h in
theorem inverseTriangular_mem (x y : E) (hx : (x,y) ∈ d.graph) :
    (S.symm x,S.symm y+inverseTriangularDefect S T x) ∈ d.graph := by
  apply (h _ _).mpr
  change (S (S.symm x),S (S.symm y+ -(S.symm (T (S.symm x))))+T (S.symm x)) ∈ d.graph
  rw [_root_.map_add,_root_.map_neg,S.apply_symm_apply,S.apply_symm_apply,S.apply_symm_apply,neg_add_cancel_right]
  exact hx

end Inverse
end Bost.Lafforgue.Dirac

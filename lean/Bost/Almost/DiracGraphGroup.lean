module

public import Bost.Almost.DiracDualGraphTransport

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Group G]
    {d : E →ₗ.[ℂ] E} (U : G →* (E →L[ℂ] E))
    (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)

include hU in
def diagonalGraphLinearRep : G →* (d.graph →L[ℂ] d.graph) where
  toFun g := ((((U g).comp (fst ℂ E E)).prod ((U g).comp (snd ℂ E E))).comp d.graph.subtypeL).codRestrict d.graph
    (fun x => hU g _ _ x.property)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (U 1 x.val.1,U 1 x.val.2)=x.val
    rw [map_one,_root_.one_apply_eq_self,_root_.one_apply_eq_self]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (U (g*h) x.val.1,U (g*h) x.val.2)=(U g (U h x.val.1),U g (U h x.val.2))
    rw [map_mul]
    rfl

omit [CompleteSpace E] in
@[simp] theorem diagonalGraphLinearRep_apply (g : G) (x : d.graph) :
    (diagonalGraphLinearRep U hU g x).val=(U g x.val.1,U g x.val.2) := rfl

variable (hd : Dense (d.domain : Set E)) (hunit : ∀ g, star (U g⁻¹)=U g)

include hd hunit hU in
theorem adjointGraph_group_mem (g : G) (x y : E) (hx : (x,y) ∈ d†.graph) : (U g x,U g y) ∈ d†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff] at hx ⊢
  intro a b hab
  have he := hx _ _ (hU g⁻¹ a b hab)
  have hstar : (U g⁻¹).adjoint=U g := hunit g
  change ⟪b,U g x⟫_ℂ-⟪a,U g y⟫_ℂ=0
  rw [← hstar,adjoint_inner_right,adjoint_inner_right]
  exact he

end Bost.Lafforgue.Dirac

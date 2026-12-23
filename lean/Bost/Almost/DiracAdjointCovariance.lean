module

public import Bost.Lafforgue.Dirac.Transform

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E}

theorem adjointGraph_commutator (hd : Dense (d.domain : Set E)) (A K : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph → (A x,A y+K x) ∈ d.graph)
    {y z : E} (hy : (y,z) ∈ d†.graph) :
    (star A y,star A z-star K y) ∈ d†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff] at hy ⊢
  intro a b hab
  change ⟪b,star A y⟫_ℂ-⟪a,star A z-star K y⟫_ℂ = 0
  have he : ⟪A b+K a,y⟫_ℂ - ⟪A a,z⟫_ℂ = 0 := hy _ _ (h a b hab)
  rw [inner_add_left] at he
  rw [inner_sub_right]
  simp only [star_eq_adjoint, adjoint_inner_right]
  rw [← sub_eq_zero.mp he]
  ring

omit [CompleteSpace E] in
theorem graph_of_mem_domain {x : E} (hx : x ∈ d.domain) : (x,tot d x) ∈ d.graph := by
  rw [tot_of_mem hx]
  exact d.mem_graph ⟨x,hx⟩

omit [CompleteSpace E] in
theorem tot_eq_of_graph {x y : E} (h : (x,y) ∈ d.graph) : tot d x = y := by
  obtain ⟨u,hu,hv⟩ := d.mem_graph_iff.mp h
  exact (congrArg (tot d) hu).symm.trans ((tot_coe u).trans hv)

end Bost.Lafforgue.Dirac

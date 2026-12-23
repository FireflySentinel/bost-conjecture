module

public import Bost.Almost.ClosedRange
public import Bost.Almost.DiracAdjointCovariance

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E}

theorem tot_add_adjoint {x : E} (hx : x ∈ (d+d†).domain) :
    tot (d+d†) x = tot d x + tot (d†) x := by
  rw [tot_of_mem hx,tot_of_mem hx.1,tot_of_mem hx.2]
  rfl

theorem add_adjoint_norm_controls (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0)
    {x : E} (hx : x ∈ (d+d†).domain) :
    ‖tot d x‖ ≤ ‖tot (d+d†) x‖ ∧ ‖tot (d†) x‖ ≤ ‖tot (d+d†) x‖ := by
  have ho := differential_adjoint_inner_zero hd hsq ⟨x,hx.1⟩ ⟨x,hx.2⟩
  rw [← tot_of_mem hx.1, ← tot_of_mem hx.2] at ho
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [← tot_add_adjoint hx] at he
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by nlinarith [sq_nonneg ‖tot (d†) x‖]),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by nlinarith [sq_nonneg ‖tot d x‖])⟩

omit [CompleteSpace E] in
def boundedAfterPartial (D : E →ₗ.[ℂ] E) (S : E →L[ℂ] E) (hS : ∀ x, S x ∈ D.domain)
    (c : ℝ) (h : ∀ x, ‖tot D (S x)‖ ≤ c * ‖x‖) : E →L[ℂ] E :=
  (D.toFun.comp ((S : E →ₗ[ℂ] E).codRestrict D.domain hS)).mkContinuous c
    (fun x => (congrArg norm (tot_of_mem (hS x))) ▸ h x)

omit [CompleteSpace E] in
theorem boundedAfterPartial_apply (D : E →ₗ.[ℂ] E) (S : E →L[ℂ] E) (hS : ∀ x, S x ∈ D.domain)
    (c : ℝ) (h : ∀ x, ‖tot D (S x)‖ ≤ c * ‖x‖) (x : E) :
    boundedAfterPartial D S hS c h x = tot D (S x) := (tot_of_mem (hS x)).symm

theorem addAdjoint_covariant (hd : Dense (d.domain : Set E)) (A A' K K' : E →L[ℂ] E)
    (hA : star A' = A)
    (h : ∀ x y : E, (x,y) ∈ d.graph → (A x,A y+K x) ∈ d.graph)
    (h' : ∀ x y : E, (x,y) ∈ d.graph → (A' x,A' y+K' x) ∈ d.graph)
    {x : E} (hx : x ∈ (d+d†).domain) :
    A x ∈ (d+d†).domain ∧ tot (d+d†) (A x)-A (tot (d+d†) x) = (K-star K') x := by
  have h₁ : (A x,A (tot d x)+K x) ∈ d.graph := h _ _ (graph_of_mem_domain hx.1)
  have h₂ : (A x,A (tot (d†) x)-star K' x) ∈ d†.graph := by
    have hG := adjointGraph_commutator hd A' K' h' (graph_of_mem_domain hx.2)
    rwa [hA] at hG
  have hAx : A x ∈ (d+d†).domain :=
    ⟨LinearPMap.mem_domain_of_mem_graph h₁,LinearPMap.mem_domain_of_mem_graph h₂⟩
  refine ⟨hAx,?_⟩
  rw [tot_add_adjoint hAx,tot_add_adjoint hx,tot_eq_of_graph h₁,tot_eq_of_graph h₂,A.map_add,_root_.sub_apply]
  abel

end Bost.Lafforgue.Dirac

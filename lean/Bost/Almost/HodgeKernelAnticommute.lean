module

public import Bost.Almost.HodgeGraphKernelGrading

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (Γ : E→L[ℂ] E)
    (hΓ : ∀ x y : E, (x,y) ∈ d.graph → (Γ x,-Γ y) ∈ d.graph)

omit [CompleteSpace E] in
include hΓ in
theorem pker_preserved_anticommute (x : E) (hx : x ∈ pker d) : Γ x ∈ pker d := by
  obtain ⟨hx₀,hx₁⟩ := mem_pker.mp hx
  have hxg : (x,0) ∈ d.graph := d.mem_graph_iff.mpr ⟨⟨x,hx₀⟩,rfl,hx₁⟩
  have h := hΓ _ _ hxg
  rw [_root_.map_zero,neg_zero] at h
  obtain ⟨u,hu₁,hu₂⟩ := d.mem_graph_iff.mp h
  have hu : (u:E)=Γ x := hu₁
  have hmem : Γ x ∈ d.domain := hu ▸ u.property
  have he : (⟨Γ x,hmem⟩ : d.domain)=u := Subtype.ext hu.symm
  exact mem_pker.mpr ⟨hmem,(congrArg d he).trans hu₂⟩

end Bost.Lafforgue.Dirac

module

public import Bost.KK.External.TensorObject

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.Criterion.Gamma.Regular

open KK KK.External OAI.WeakPureInfiniteness

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem tensor_closed_induction.{w} {A B : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B] {p : External.Tensor A B → Prop}
    (hc : IsClosed {z | p z}) (h0 : p 0) (ha : ∀ a b, p a → p b → p (a+b))
    (hs : ∀ (c : ℂ) a, p a → p (c • a))
    (he : ∀ a b, p (External.shrinkUp (minimalElementary a b))) (z : External.Tensor A B) : p z := by
  let up : MinimalTensor A B →⋆ₙₐ[ℂ] External.Tensor A B := External.shrinkUp
  have hup : Continuous up := AddMonoidHomClass.continuous_of_bound up 1 fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le up x
  have h : ∀ x : MinimalTensor A B, p (up x) := by
    intro x
    have hx := dense_minimalElementary (A := A) (D := B) x
    refine closure_minimal ?_ (hc.preimage hup) hx
    intro y hy
    change p (up y)
    refine Submodule.span_induction (p := fun y _ => p (up y)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨a,b⟩, rfl⟩
      exact he a b
    · rw [map_zero]
      exact h0
    · intro y y' _ _ h₁ h₂
      rw [map_add]
      exact ha _ _ h₁ h₂
    · intro c y _ h₁
      rw [map_smul]
      exact hs c _ h₁
  have hz : up (External.shrinkDown z) = z := External.shrinkEquiv.symm_apply_apply z
  rw [← hz]
  exact h _

end Bost.Criterion.Gamma.Regular

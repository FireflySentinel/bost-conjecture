module

public import Bost.KK.External.TensorAlgebra

@[expose] public section

noncomputable section
open Bost.KK.External OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

universe u

variable {A N : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra N]

theorem tensorLinear_mem_of_elementary {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (F : MinimalTensor A N →L[ℂ] V') (S : Submodule ℂ V') (hS : IsClosed (S : Set V'))
    (h : ∀ a n, F (minimalElementary a n) ∈ S) (a : MinimalTensor A N) : F a ∈ S := by
  let Q := S.comap F.toLinearMap
  have hQ : IsClosed (Q : Set (MinimalTensor A N)) := hS.preimage F.continuous
  have hspan : Submodule.span ℂ (Set.range fun p : A × N => minimalElementary p.1 p.2) ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,n⟩,rfl⟩
    exact h b n
  exact closure_minimal hspan hQ (dense_minimalElementary a)

end Bost.Analytic.ContinuousKasparovCycle

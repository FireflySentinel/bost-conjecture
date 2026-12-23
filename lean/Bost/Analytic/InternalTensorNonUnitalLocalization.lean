module

public import Bost.Analytic.HilbertModuleApproximateUnit
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {B C : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] (M : HilbertModule ℂ B) (N T : HilbertModule ℂ C)

theorem mixedCompact_creation_comp_of_localCompact
    (J : M.V →L[ℂ] N.V →L[ℂ] T.V) (ρ : B → N.V →L[ℂ] N.V)
    (hJ : ∀ x b, J (M.right b x)=(J x).comp (ρ b))
    (hRight : ∀ x y a, J x (N.right a y)=T.right a (J x y))
    (D : N.V →L[ℂ] N.V) (hD : ∀ b, (ρ b).comp D ∈ N.compactOperators) (x : M.V) :
    (J x).comp D ∈ N.mixedCompactOperators T := by
  let F := ((ContinuousLinearMap.compL ℂ N.V N.V T.V).flip D).comp J
  have hClosed := (Submodule.isClosed_topologicalClosure _ : IsClosed (N.mixedCompactOperators T : Set _)).preimage F.continuous
  refine closure_minimal ?_ hClosed (M.mem_closure_right_range x)
  rintro _ ⟨b,rfl⟩
  change (J (M.right b x)).comp D ∈ N.mixedCompactOperators T
  rw [hJ,ContinuousLinearMap.comp_assoc]
  exact N.comp_compact_mem_mixedCompact T (J x) (hRight x) (hD b)

end Bost.Analytic.HilbertModule

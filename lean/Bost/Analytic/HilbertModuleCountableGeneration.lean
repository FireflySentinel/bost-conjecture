module

public import Bost.Analytic.HilbertModuleApproximateUnit
public import Bost.Analytic.KasparovCycle

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

omit [StarModule 𝕜 B] in
theorem countablyGenerated_of_countable_span {W : Set M.V} (hW : W.Countable)
    (hRight : ∀ x ∈ W, x ∈ closure (range fun b : B => M.right b x))
    (hDense : Dense (Submodule.span 𝕜
      (W ∪ range (fun z : W × B => M.right z.2 z.1.val)) : Set M.V)) : M.CountablyGenerated := by
  obtain ⟨v,hv⟩ := countable_iff_exists_subset_range.mp hW
  let S := {z : M.V | ∃ n b, M.right b (v n) = z}
  let U := Submodule.span 𝕜 S
  have hmem (x : M.V) (hx : x ∈ W) (b : B) : M.right b x ∈ U := by
    obtain ⟨n,rfl⟩ := hv hx
    exact Submodule.subset_span ⟨n,b,rfl⟩
  have h₀ : W ∪ range (fun z : W × B => M.right z.2 z.1.val) ⊆ (U.topologicalClosure : Set M.V) := by
    intro x hx
    rcases hx with hx | ⟨⟨w,b⟩,rfl⟩
    · have hsub : range (fun b : B => M.right b x) ⊆ (U : Set M.V) := by
        rintro _ ⟨b,rfl⟩
        exact hmem x hx b
      exact closure_mono hsub (hRight x hx)
    · exact U.le_topologicalClosure (hmem w.val w.property b)
  have hspan := Submodule.span_le.mpr h₀
  refine ⟨v,fun x => ?_⟩
  exact closure_minimal hspan (Submodule.isClosed_topologicalClosure _) (hDense x)

theorem complex_countablyGenerated_of_countable_span {D : Type*} [NonUnitalCStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (N : HilbertModule ℂ D) {W : Set N.V} (hW : W.Countable)
    (hDense : Dense (Submodule.span ℂ
      (W ∪ range (fun z : W × D => N.right z.2 z.1.val)) : Set N.V)) : N.CountablyGenerated :=
  N.countablyGenerated_of_countable_span hW (fun x _ => N.mem_closure_right_range x) hDense

end Bost.Analytic.HilbertModule

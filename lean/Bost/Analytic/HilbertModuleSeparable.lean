module

public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public section

noncomputable section
open Set TopologicalSpace

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)

theorem separableSpace_of_countablyGenerated [SeparableSpace B] (hM : M.CountablyGenerated) :
    SeparableSpace M.V := by
  obtain ⟨v,hv⟩ := hM
  let S : ℕ → Set M.V := fun n => range fun b : B => M.right b (v n)
  have hs (n : ℕ) : IsSeparable (S n) := by
    change IsSeparable (range (M.right.flip (v n)))
    rw [← image_univ]
    exact (isSeparable_univ_iff.mpr inferInstance).image (M.right.flip (v n)).continuous
  have hS : (⋃ n, S n) = {z : M.V | ∃ n b, M.right b (v n) = z} := by
    ext z
    simp only [S, mem_iUnion, mem_range, mem_ofPred_eq]
  have hd : Dense (Submodule.span ℂ (⋃ n, S n) : Set M.V) := hS.symm ▸ hv
  have hsep := (IsSeparable.iUnion hs).span (R := ℂ)
  have hwhole : IsSeparable (univ : Set M.V) := hd.closure_eq ▸ hsep.closure
  exact isSeparable_univ_iff.mp hwhole

variable [PartialOrder B] [StarOrderedRing B]

theorem countablyGenerated_of_separableSpace [SeparableSpace M.V] : M.CountablyGenerated := by
  obtain ⟨S,hSc,hSd⟩ := exists_countable_dense M.V
  apply M.complex_countablyGenerated_of_countable_span hSc
  exact hSd.mono fun x hx => Submodule.subset_span (Or.inl hx)

end Bost.Analytic.HilbertModule

module

public import Bost.Analytic.HilbertModuleRestriction
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section
open Set
open scoped Classical Topology

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] (M : HilbertModule 𝕜 B)

theorem exists_countable_coefficients_for_span {J : Type*} [Countable J] (x : J → M.V) (W : Set M.V)
    (hx : ∀ j, x j ∈ closure (Submodule.span 𝕜 (range fun p : W × B => M.right p.2 p.1.val) : Set M.V)) :
    ∃ S : Set B, S.Countable ∧ ∀ (D : NonUnitalStarSubalgebra 𝕜 B), S ⊆ (D : Set B) →
      ∀ j, x j ∈ M.closedVectorSpan (M.coefficientVectors D W) := by
  let R (p : W × B) := M.right p.2 p.1.val
  have hSeq (j : J) := mem_closure_iff_seq_limit.mp (hx j)
  choose a ha ht using hSeq
  have hRep (j : J) (n : ℕ) : ∃ f : (W × B) →₀ 𝕜, Finsupp.linearCombination 𝕜 R f = a j n :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (ha j n)
  choose f hf using hRep
  let supportCoefficients (j : J) (n : ℕ) : Set B := Prod.snd '' ((f j n).support : Set (W × B))
  let S := ⋃ j, ⋃ n, supportCoefficients j n
  have hS : S.Countable := countable_iUnion fun j => countable_iUnion fun n =>
    ((f j n).support.finite_toSet.countable).image Prod.snd
  refine ⟨S, hS, fun D hD j => ?_⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨a j, fun n => ?_, ht j⟩
  rw [← hf j n, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro p hp
  have hpD : p.2 ∈ D := hD (mem_iUnion_of_mem j (mem_iUnion_of_mem n ⟨p, hp, rfl⟩))
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(p.1, (⟨p.2, hpD⟩ : D)), rfl⟩))

end Bost.Analytic.HilbertModule

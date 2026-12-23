module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section
open scoped Classical Topology
open Set Filter

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] (M : HilbertModule 𝕜 B)
  {J : Type*} [Countable J] (T : J → (M.V →L[𝕜] M.V))

theorem exists_countable_compact_vectors (hT : ∀ j, T j ∈ M.compactOperators) :
    ∃ W : Set M.V, W.Countable ∧
      ∀ V : Submodule 𝕜 M.V, W ⊆ V → ∀ j,
        T j ∈ (Submodule.span 𝕜 (range fun p : V × V => M.rankOne p.1.val p.2.val)).topologicalClosure := by
  let F := Submodule.span 𝕜 (range fun p : M.V × M.V => M.rankOne p.1 p.2)
  have hC (j : J) : T j ∈ closure (F : Set (M.V →L[𝕜] M.V)) := hT j
  choose a ha ht using fun j => mem_closure_iff_seq_limit.mp (hC j)
  have hf' (j : J) (n : ℕ) :
      ∃ m : (M.V × M.V) →₀ 𝕜, Finsupp.linearCombination 𝕜
        (fun p : M.V × M.V => M.rankOne p.1 p.2) m = a j n :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (ha j n)
  choose f hf using hf'
  let S (j : J) (n : ℕ) : Set (M.V × M.V) := ↑((f j n).support)
  let W : Set M.V := ⋃ j, ⋃ n, Prod.fst '' S j n ∪ Prod.snd '' S j n
  have hW : W.Countable := countable_iUnion fun j => countable_iUnion fun n =>
    (((f j n).support.finite_toSet.countable).image Prod.fst).union
      (((f j n).support.finite_toSet.countable).image Prod.snd)
  refine ⟨W,hW,fun V hV j => ?_⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨a j,fun n => ?_,ht j⟩
  rw [← hf j n,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro p hp
  have h₁ : p.1 ∈ V := hV (mem_iUnion_of_mem j (mem_iUnion_of_mem n (Or.inl ⟨p,hp,rfl⟩)))
  have h₂ : p.2 ∈ V := hV (mem_iUnion_of_mem j (mem_iUnion_of_mem n (Or.inr ⟨p,hp,rfl⟩)))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨p.1,h₁⟩,⟨p.2,h₂⟩),rfl⟩)

end Bost.Analytic.HilbertModule

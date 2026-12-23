module

public import Mathlib.Data.Set.Countable

@[expose] public section

open Set

namespace Bost.Analytic

variable {J V : Type*} [Countable J] (T : J → V → V)

private def operationStage (W : Set V) : ℕ → Set V
  | 0 => W
  | n + 1 => operationStage W n ∪ ⋃ j, T j '' operationStage W n

private theorem countable_operationStage {W : Set V} (hW : W.Countable) (n : ℕ) :
    (operationStage T W n).Countable := by
  induction n with
  | zero => exact hW
  | succ n hn => exact hn.union (countable_iUnion fun j => hn.image (T j))

theorem exists_countable_invariant_hull {W : Set V} (hW : W.Countable) :
    ∃ W' : Set V, W'.Countable ∧ W ⊆ W' ∧ ∀ j, MapsTo (T j) W' W' := by
  let W' := ⋃ n, operationStage T W n
  refine ⟨W', countable_iUnion (countable_operationStage T hW), subset_iUnion (operationStage T W) 0, ?_⟩
  intro j v hv
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion_of_mem j ⟨v,hn,rfl⟩)⟩

end Bost.Analytic

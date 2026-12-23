module

public import Bost.Analytic.CosetGraph
public import Bost.Analytic.WeightedAction
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

open Set

namespace Bost.Analytic.CosetGraph

section WalkBall

variable {X : Type*} (Γ : SimpleGraph X) (F : X → Finset X)

noncomputable def walkBall : ℕ → X → Finset X
  | 0, x => {x}
  | n + 1, x => by
    classical
    exact (F x).biUnion (walkBall n)

theorem mem_walkBall_of_length_le (hF : ∀ {x y}, x = y ∨ Γ.Adj x y → y ∈ F x) {x y : X}
    (p : Γ.Walk x y) {n : ℕ} (hp : p.length ≤ n) : y ∈ walkBall F n x := by
  classical
  induction n generalizing x y with
  | zero =>
    cases p with
    | nil => simp [walkBall]
    | cons h p => simp at hp
  | succ n ih =>
    cases p with
    | nil =>
      exact Finset.mem_biUnion.mpr ⟨x, hF (.inl rfl), ih .nil (Nat.zero_le _)⟩
    | cons h p =>
      exact Finset.mem_biUnion.mpr ⟨_, hF (.inr h), ih p (Nat.le_of_succ_le_succ hp)⟩

theorem card_walkBall_le (d : ℕ) (hF : ∀ x, (F x).card ≤ d) (n : ℕ) (x : X) :
    (walkBall F n x).card ≤ d ^ n := by
  classical
  induction n generalizing x with
  | zero => simp [walkBall]
  | succ n ih =>
    unfold walkBall
    calc
      _ ≤ (F x).card * d ^ n := Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => ih y)
      _ ≤ d ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hF x)

end WalkBall

variable {Q : Type*} [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]
  (U : OpenSubgroup Q) (C : Set Q)

noncomputable def continuousLength (hgen : Subgroup.closure C = ⊤) : ContinuousLength Q where
  toFun g := length U C g
  continuous_toFun := continuous_of_discreteTopology.comp (continuous_length U C)
  nonneg _ := Nat.cast_nonneg _
  one := by simp [length]
  inv g := by rw [length_inv U C hgen g]
  mul_le g h := by exact_mod_cast length_mul_le U C hgen g h

theorem finite_closedBall_and_ncard_le (hgen : Subgroup.closure C = ⊤)
    (hU : IsCompact (U : Set Q)) (hC : IsCompact C) : ∃ d : ℕ, 1 ≤ d ∧
    ∀ (n : ℕ) (x : Vertex U),
      let B := {y | (graph U C).dist x y ≤ n}
      B.Finite ∧ B.ncard ≤ d ^ n := by
  classical
  let S (x : Vertex U) := insert x ((finite_neighborSet U C hU hC x).toFinset)
  refine ⟨(S (base U)).card, Finset.card_pos.mpr ⟨base U, Finset.mem_insert_self ..⟩, ?_⟩
  have hmem {x y : Vertex U} : x = y ∨ (graph U C).Adj x y → y ∈ S x := by
    rintro (rfl | h)
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem ((finite_neighborSet U C hU hC _).mem_toFinset.mpr h)
  have hS (x : Vertex U) : (S x).card ≤ (S (base U)).card := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    apply Finset.card_le_card_of_injOn (fun y => g⁻¹ • y)
    · intro y hy
      have h : (QuotientGroup.mk g : Vertex U) = y ∨ (graph U C).Adj (QuotientGroup.mk g) y := by
        rcases Finset.mem_insert.mp hy with h | h
        · exact .inl h.symm
        · exact .inr ((finite_neighborSet U C hU hC _).mem_toFinset.mp h)
      have he : g⁻¹ • (QuotientGroup.mk g : Vertex U) = base U := by
        change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk 1
        rw [inv_mul_cancel]
      apply hmem
      rcases h with rfl | h
      · exact Or.inl he.symm
      · exact Or.inr (he ▸ adj_smul U C g⁻¹ h)
    · exact (MulAction.injective _).injOn
  intro n x
  have hsub : {y | (graph U C).dist x y ≤ n} ⊆ (walkBall S n x : Set (Vertex U)) := by
    intro y hy
    obtain ⟨p, hp⟩ := (connected U C hgen).exists_walk_length_eq_dist x y
    exact mem_walkBall_of_length_le (graph U C) S hmem p (hp ▸ hy)
  have hf := (walkBall S n x).finite_toSet.subset hsub
  exact ⟨hf, (Set.ncard_le_ncard hsub (walkBall S n x).finite_toSet).trans
    (by simpa using card_walkBall_le S _ hS n x)⟩

end Bost.Analytic.CosetGraph

module

public import Bost.Strict.SingleLoop

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

omit [BottData 𝕜] in
theorem block_live {p : Y 𝕜 G ι} {q : Y 𝕜 G κ} {i : Slots (ι ⊕ κ)}
    (h : live (block p q) i) :
    Sum.elim (live p) (live q) (interleave ι κ i) := by
  obtain ⟨j,hj⟩ := h
  have he (i j : Slots (ι ⊕ κ)) :
      base (ι ⊕ κ) (Ell1 G 𝕜) i j =
      fromBlocks (base ι _) 0 0 (base κ _) (interleave ι κ i) (interleave ι κ j) :=
    congrArg (fun y => y.val.2 i j) (block_base (𝕜 := 𝕜) (G := G) (X := EFin G)
      (ι := ι) (κ := κ)).symm
  rw [he,he] at hj
  change fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ i) (interleave ι κ j) ≠ _ ∨
    fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ j) (interleave ι κ i) ≠ _ at hj
  cases hi : interleave ι κ i <;> cases hk : interleave ι κ j <;> rw [hi,hk] at hj
  · exact ⟨_,hj⟩
  · simp at hj
  · simp at hj
  · exact ⟨_,hj⟩

omit [BottData 𝕜] in
theorem block_single {p : Y 𝕜 G ι} {q : Y 𝕜 G κ} (hp : Single p) (hq : Single q)
    (e : p.val.2 = base ι _ ∨ q.val.2 = base κ _) : Single (block p q) := by
  intro i j hi hj
  have h := block_live hi
  have k := block_live hj
  change ∃ g : G, Sum.elim p.val.1 q.val.1 (interleave ι κ i) =
    g • Sum.elim p.val.1 q.val.1 (interleave ι κ j)
  cases ei : interleave ι κ i <;> cases ej : interleave ι κ j <;> rw [ei] at h <;> rw [ej] at k
  · exact hp _ _ h k
  · rcases e with e|e
    · exact (used_base _ (e ▸ (show Used p.val.2 _ from h))).elim
    · exact (used_base _ (e ▸ (show Used q.val.2 _ from k))).elim
  · rcases e with e|e
    · exact (used_base _ (e ▸ (show Used p.val.2 _ from k))).elim
    · exact (used_base _ (e ▸ (show Used q.val.2 _ from h))).elim
  · exact hq _ _ h k

omit [BottData 𝕜] in
theorem single_dead {p : Y 𝕜 G ι} (h : p.val.2 = base ι _) : Single p :=
  fun i _ hi => (used_base i (h ▸ (show Used p.val.2 i from hi))).elim

def padR (p : SLoop 𝕜 G ι N) (q : Loops 𝕜 G (EFin G) κ N) (h : ∀ x, (q x).val.2 = base κ _) :=
  onlyS (join (dropS p) q) (fun x => block_single (p x).property (single_dead (h x)) (Or.inr (h x)))

def padL (q : Loops 𝕜 G (EFin G) κ N) (p : SLoop 𝕜 G ι N) (h : ∀ x, (q x).val.2 = base κ _) :=
  onlyS (join q (dropS p)) (fun x => block_single (single_dead (h x)) (p x).property (Or.inl (h x)))

end Bost.Strict

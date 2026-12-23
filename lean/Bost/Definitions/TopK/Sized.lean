module

public import Definitions.TopK.Cubes
public import Definitions.TopK.Map

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec Telescope GenLoop Cubes

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j : ℤ} {a : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

def smallClass (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : K 𝕜 A j :=
  classOf (place (fit h) p)

def delayedClass : ∀ (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    Cubes A ι (axis 𝕜 j (a+1)) →
    Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → K 𝕜 A j
  | 0, a, _, _, _, p, h => smallClass a p (by simpa using h)
  | k+1, a, _, _, _, p, h =>
    delayedClass k (a+1) (susp p) (by
      have nextCard (J : Type) [Fintype J] :
          Fintype.card (Next 𝕜 J) = Fintype.card J * (2 * Fintype.card (BI 𝕜)) := by
        rw [Fintype.card_prod, Fintype.card_sum, two_mul, add_mul, mul_add]
      have widthCard :
          Fintype.card (Width 𝕜 (a+1)) = 2 * Fintype.card (Next 𝕜 (Width 𝕜 a)) := by
        change Fintype.card (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)) = _
        rw [Fintype.card_sum, two_mul]
      rw [widthCard, nextCard, nextCard, ← mul_assoc (k+1), ← mul_assoc ((k+1)*2)]
      have hk : k + 2 ≤ (k+1)*2 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_two]
        exact Nat.add_le_add_right (Nat.le_add_right k k) 2
      exact Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ hk)))

variable [NeZero (BottData.c 𝕜)]

def classAt (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1))) : K 𝕜 A j :=
  delayedClass (Fintype.card ι) a p
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by
      have nonemptyWidth (b : ℕ) : Nonempty (Width 𝕜 b) := by
        induction b with
        | zero => exact ⟨()⟩
        | succ b ih =>
          have : Nonempty (Width 𝕜 b) := ih
          change Nonempty (Next 𝕜 (Width 𝕜 b) ⊕ Next 𝕜 (Width 𝕜 b))
          infer_instance
      have : Nonempty (Width 𝕜 a) := nonemptyWidth a
      exact Fintype.card_pos)))

end Bost.TopK

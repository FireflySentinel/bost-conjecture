import Bost.Telescope.Cone

/-! # Delayed evaluation of an arbitrary finite representative -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]

namespace SeqCone
variable (c : SeqCone 𝕜 G X j A)

/-- After `k` suspensions the representative fits the prescribed size. -/
def delayed : ∀ (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)) →
    Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → A
  | 0, a, _, _, _, p, h => c.small a p (by simpa using h)
  | k+1, a, _, _, _, p, h => delayed k (a+1) (susp p) (bound_step h)

theorem one_more (k a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (k+2) * Fintype.card (Width 𝕜 a)) :
    c.delayed (k+1) a p h' = c.delayed k a p h := by
  induction k generalizing a ι with
  | zero =>
    simp only [delayed]
    exact c.small_step p (by simpa using h) (by simpa using bound_step (k:=0) h')
  | succ k ih =>
    exact ih (a+1) (susp p) (bound_step h) (bound_step h')

theorem delay_le {k l : ℕ} (hkl : k ≤ l) (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (l+1) * Fintype.card (Width 𝕜 a)) :
    c.delayed l a p h' = c.delayed k a p h := by
  induction l,hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have h₁ := h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
    exact (c.one_more l a p h₁ h').trans (ih h₁)

variable [NeZero (BottData.c 𝕜)]

def read (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) : A :=
  c.delayed (Fintype.card ι) a p ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))

theorem read_eq (k a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a)) :
    c.read a p = c.delayed k a p h := by
  unfold read
  rcases le_total k (Fintype.card ι) with h'|h'
  · exact c.delay_le h' a p _ _
  · exact (c.delay_le h' a p _ _).symm

theorem read_now (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) :
    c.read a p = c.small a p h := by
  rw [c.read_eq 0 a p (by simpa using h),delayed]

theorem read_step (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    c.read (a+1) (susp p) = c.read a p := by
  have h : Fintype.card ι ≤ (Fintype.card ι + 2) * Fintype.card (Width 𝕜 a) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a))
  rw [c.read_eq (Fintype.card ι + 1) a p h,delayed]
  exact c.read_eq (Fintype.card ι) (a+1) (susp p) _

end SeqCone

end Bost.Telescope

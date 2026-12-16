import Bost.Telescope.Delay

/-! # Homotopy, addition and stabilization of delayed representatives -/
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

theorem suspend_concat (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    susp (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (Sum.inl i) (susp p) (susp q) := by
  rw [susp_trans]
  exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
    @transAt _ _ _ _ d (Sum.inl i) (susp p) (susp q)) (Subsingleton.elim _ _)

namespace SeqCone

variable [NeZero (BottData.c 𝕜)] (c : SeqCone 𝕜 G X j A)

theorem read_hom (a : ℕ) {p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))}
    (h : GenLoop.Homotopic p q) : c.read a p = c.read a q := by
  suffices ∀ (k : ℕ), Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → c.read a p = c.read a q from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro k hk
  induction k generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a) := by simpa using hk
    rw [c.read_now a p hp,c.read_now a q hp]
    exact c.hom a (place_hom (fit hp) h)
  | succ k ih =>
    rw [← c.read_step a p,← c.read_step a q]
    exact ih (a+1) (susp_hom h) (bound_step hk)

theorem read_join (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    c.read a (transAt i p q) = c.read a p + c.read a q := by
  suffices ∀ (k : ℕ), Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) →
      c.read a (transAt i p q) = c.read a p + c.read a q from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro k hk
  induction k generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a) := by simpa using hk
    rw [c.read_now a _ hp,c.read_now a p hp,c.read_now a q hp]
    unfold small
    rw [place_trans,c.join]
  | succ k ih =>
    rw [← c.read_step a (transAt i p q),← c.read_step a p,← c.read_step a q,suspend_concat]
    exact ih (a+1) (Sum.inl i) (susp p) (susp q) (bound_step hk)

theorem read_expand (a : ℕ) {p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))}
    {q : OrbitLoop 𝕜 G X κ (axis 𝕜 j (a+1))} (h : Expands p q) :
    c.read a p = c.read a q := by
  suffices ∀ (k : ℕ), Fintype.card κ ≤ (k+1) * Fintype.card (Width 𝕜 a) → c.read a p = c.read a q from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro k hk
  induction k generalizing a ι κ with
  | zero =>
    have hq : Fintype.card κ ≤ Fintype.card (Width 𝕜 a) := by simpa using hk
    rw [c.read_now a p (h.size.trans hq),c.read_now a q hq]
    exact c.small_expand h _ _
  | succ k ih =>
    rw [← c.read_step a p,← c.read_step a q]
    exact ih (a+1) h.suspend (bound_step hk)

theorem read_value (a : ℕ) (p : CubeAt 𝕜 G X j a) : c.read a p = c.value a p := by
  rw [c.read_now a p le_rfl]
  exact c.read_small (Expands.refl p) le_rfl

end SeqCone

end Bost.Telescope

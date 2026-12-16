import Bost.Telescope.Later

/-! # Lifting and detecting based homotopies after stabilization -/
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
variable [NeZero (BottData.d 𝕜)]

variable (u : OrHom.Arrow G X Y) {a c : ℕ}

/-- Every based family in the target admits a lift up to based homotopy
after finitely many applications of the structure map. -/
theorem lift_after (hf : Function.Surjective (induced 𝕜 j u)) (p : CubeAt 𝕜 G Y j a) :
    ∃ b, ∃ h : a ≤ b, ∃ q : CubeAt 𝕜 G X j b,
      GenLoop.Homotopic (later h p) (u.loop q) := by
  obtain ⟨x,hx⟩ := hf (enter a p)
  obtain ⟨c,q,rfl⟩ := represents x
  rw [induced_enter] at hx
  obtain ⟨b,h,k,hb⟩ := (common_stage p (u.loop q)).mp hx.symm
  exact ⟨b,h,later k q,by rw [loop_later]; exact hb⟩

/-- Equality of the images after passage to a common stage is detected
by a based homotopy in the source at a possibly later stage. -/
theorem detect_after (hf : Function.Injective (induced 𝕜 j u))
    (p : CubeAt 𝕜 G X j a) (q : CubeAt 𝕜 G X j c) :
    (∃ b, ∃ h : a ≤ b, ∃ k : c ≤ b,
      GenLoop.Homotopic (later h (u.loop p)) (later k (u.loop q))) ↔
    ∃ b, ∃ h : a ≤ b, ∃ k : c ≤ b, GenLoop.Homotopic (later h p) (later k q) := by
  rw [← common_stage,← common_stage,← induced_enter,← induced_enter,hf.eq_iff]

theorem detect_same (hf : Function.Injective (induced 𝕜 j u))
    (p q : CubeAt 𝕜 G X j a) (e : GenLoop.Homotopic (u.loop p) (u.loop q)) :
    ∃ b, ∃ h : a ≤ b, GenLoop.Homotopic (later h p) (later h q) := by
  rw [← enter_eq_iff,← hf.eq_iff,induced_enter,induced_enter]
  exact congrArg (includeAt a) (element_hom a e)

end Bost.Telescope

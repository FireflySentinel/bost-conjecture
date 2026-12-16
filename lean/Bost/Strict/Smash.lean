import Bost.Strict.Spin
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

section
variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] {a₀ : A} {d₀ : D}
    (f : Euclid (B 𝕜) → A → D)
    (hc : Continuous fun z : Euclid (B 𝕜) × A => f z.1 z.2)
    (hu : ∀ v, f v a₀ = d₀) (ho : ∀ {v}, 1 ≤ ‖v‖ → ∀ x, f v x = d₀)

/-- The loop `(x, y) ↦ f y (p x)` on the product of two cubes. -/
def smash (p : Ω^ N A a₀) : Ω^ (N ⊕ B 𝕜) D d₀ := by
  have hl : Continuous fun x : I^(N ⊕ B 𝕜) => (fun i : N => x (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hr : Continuous fun x : I^(N ⊕ B 𝕜) => expand 1 (fun i : B 𝕜 => x (.inr i)) :=
    cont_expand continuous_const (continuous_pi fun i => continuous_apply _)
  refine ⟨⟨fun x => f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))),
    hc.comp (hr.prodMk (p.val.continuous.comp hl))⟩,?_⟩
  rintro x ⟨i,hi⟩
  change f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))) = _
  cases i with
  | inl i => rw [show p (fun i => x (.inl i)) = a₀ from p.property _ ⟨i,hi⟩,hu]
  | inr i => exact ho (expand_boundary zero_le_one ⟨i,hi⟩) _

omit [Fintype N] in
theorem smash_hom {p q : Ω^ N A a₀} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (smash f hc hu ho p) (smash f hc hu ho q) := by
  obtain ⟨H⟩ := h
  refine post_hom (fun z => f (Cyl.right 𝕜 z) (H (Cyl.left 𝕜 z)))
    (hc.comp (Cyl.cont_right.prodMk (H.continuous.comp Cyl.cont_left))) ?_ ?_ ?_
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (0,x))) (H.apply_zero (fun i => x (.inl i)))
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (1,x))) (H.apply_one (fun i => x (.inl i)))
  · rintro t x ⟨i,hi⟩
    cases i with
    | inl i =>
      have he : H (Cyl.left 𝕜 (t,x)) = a₀ :=
        (H.prop' t (fun k => x (.inl k)) ⟨i,hi⟩).trans (p.property _ ⟨i,hi⟩)
      rw [he,hu]
    | inr i => exact ho (expand_boundary zero_le_one ⟨i,hi⟩) _
end
end Bost.Strict

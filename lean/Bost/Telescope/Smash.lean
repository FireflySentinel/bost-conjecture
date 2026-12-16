import Bost.Strict.Smash

/-! # Concatenation in a suspension coordinate system -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
namespace Bost.Strict
open Spec GenLoop

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {N : Type} [DecidableEq N]
    {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] {a₀ : A} {d₀ : D}
    (f : Euclid (B 𝕜) → A → D)
    (hc : Continuous fun z : Euclid (B 𝕜) × A => f z.1 z.2)
    (hu : ∀ v, f v a₀ = d₀) (ho : ∀ {v}, 1 ≤ ‖v‖ → ∀ x, f v x = d₀)

theorem smash_trans (i : N) (p q : Ω^ N A a₀) :
    smash (𝕜:=𝕜) f hc hu ho (transAt i p q) =
      transAt (.inl i) (smash f hc hu ho p) (smash f hc hu ho q) := by
  apply GenLoop.ext
  intro x
  let l := fun j : N => x (.inl j)
  let r := fun j : B 𝕜 => x (.inr j)
  have hl (s : I) : (fun j : N => Function.update x (.inl i) s (.inl j)) =
      Function.update l i s := by
    ext j
    by_cases h : j = i <;> simp [h,l]
  have hr (s : I) : (fun j : B 𝕜 => Function.update x (.inl i) s (.inr j)) = r := by
    funext j
    simp [r]
  change f (expand 1 r) (transAt i p q l) = _
  simp only [transAt,GenLoop.coe_copy]
  change f (expand 1 r) (if (x (.inl i) : ℝ) ≤ 1 / 2 then _ else _) = _
  split
  · change _ = f (expand 1 (fun j => Function.update x (.inl i) _ (.inr j)))
      (p (fun j => Function.update x (.inl i) _ (.inl j)))
    rw [hl,hr]
  · change _ = f (expand 1 (fun j => Function.update x (.inl i) _ (.inr j)))
      (q (fun j => Function.update x (.inl i) _ (.inl j)))
    rw [hl,hr]

end Bost.Strict

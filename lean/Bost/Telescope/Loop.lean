import Bost.Telescope.Smash
import Bost.Telescope.Suspend

/-! # Suspension and concatenation of based cubes -/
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

omit [Fintype N] in
theorem susp_hom {p q : OrbitLoop 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (susp p) (susp q) :=
  smash_hom (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer h

omit [Fintype N] in
theorem right_hom {p q : OrbitLoop 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (right κ p) (right κ q) :=
  post_congr _ _ _ h

omit [Fintype N] in
theorem place_hom (e : ι ⊕ α ≃ κ) {p q : OrbitLoop 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (place e p) (place e q) :=
  post_congr _ (cont_change (coordinates 𝕜 G e)) (changeIndex (coordinates 𝕜 G e)).unit
    (right_hom (κ:=α) h)

variable [DecidableEq N] (i : N) (p q : OrbitLoop 𝕜 G X ι N)

omit [Fintype N] in
theorem right_trans :
    right κ (transAt i p q) = transAt i (right κ p) (right κ q) := by
  apply GenLoop.ext
  intro x
  change (padR 𝕜 G ι κ).act (transAt i p q x) = _
  simp only [transAt,GenLoop.coe_copy]
  split <;> rfl

omit [Fintype N] in
theorem place_trans (e : ι ⊕ α ≃ κ) :
    place e (transAt i p q) = transAt i (place e p) (place e q) := by
  unfold place
  rw [right_trans]
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G e)).act (transAt i (right α p) (right α q) x) = _
  simp only [transAt,GenLoop.coe_copy]
  split <;> rfl

omit [Fintype N] in
theorem susp_trans :
    susp (transAt i p q) = transAt (.inl i) (susp p) (susp q) :=
  smash_trans (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer i p q

end Bost.Telescope

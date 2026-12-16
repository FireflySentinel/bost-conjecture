import Bost.Telescope.Expansion
import Bost.Telescope.Tensor

/-! # Bott suspension preserves the inclusion of a summand -/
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

omit [Fintype N] in
theorem susp_relabel (e : ι ≃ κ) (p : OrbitLoop 𝕜 G X ι N) :
    susp (relabel e p) = relabel (nextEquiv 𝕜 e) (susp p) := by
  apply GenLoop.ext
  intro x
  let v := expand 1 (fun i : B 𝕜 => x (.inr i))
  let y := p (fun i => x (.inl i))
  change (beta G κ v).act ((changeIndex (coordinates 𝕜 G e)).act y) =
    (changeIndex (coordinates 𝕜 G (nextEquiv 𝕜 e))).act ((beta G ι v).act y)
  obtain ⟨T,w,z,h⟩ := fromOrbit_surj y
  rw [h]
  exact congrArg (fun z => cell w (reduce z)) (spin_change v e z)

omit [Fintype N] in
theorem susp_right (p : OrbitLoop 𝕜 G X ι N) :
    susp (right κ p) = relabel (distribute 𝕜 ι κ).symm (right (Next 𝕜 κ) (susp p)) := by
  apply GenLoop.ext
  intro x
  let v := expand 1 (fun i : B 𝕜 => x (.inr i))
  let y := p (fun i => x (.inl i))
  change (beta G (ι ⊕ κ) v).act ((padR 𝕜 G ι κ).act y) =
    (changeIndex (coordinates 𝕜 G (distribute 𝕜 ι κ).symm)).act
      ((padR 𝕜 G (Next 𝕜 ι) (Next 𝕜 κ)).act ((beta G ι v).act y))
  obtain ⟨T,w,z,h⟩ := fromOrbit_surj y
  rw [h]
  have he := spin_sum v z (idle 𝕜 G κ (Classical.arbitrary T.T))
  rw [spin_idle] at he
  exact congrArg (fun z => cell w (reduce z)) he

omit [Fintype N] in
theorem Expands.suspend {p : OrbitLoop 𝕜 G X ι N} {q : OrbitLoop 𝕜 G X κ N}
    (h : Expands p q) : Expands (susp p) (susp q) := by
  obtain ⟨e,rfl⟩ := h
  rename_i α _ _
  refine ⟨(distribute 𝕜 ι α).symm.trans (nextEquiv 𝕜 e),?_⟩
  unfold place
  rw [susp_relabel,susp_right,relabel_trans]

end Bost.Telescope

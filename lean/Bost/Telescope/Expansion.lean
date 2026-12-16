import Bost.Telescope.Blocks

/-! # Comparison of two choices of extra coordinates -/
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

/-- Addition of a reference block, followed by a choice of coordinates. -/
inductive Expands (p : OrbitLoop 𝕜 G X ι N) (q : OrbitLoop 𝕜 G X κ N) : Prop where
  | mk {α : Type} [Fintype α] [DecidableEq α] (e : ι ⊕ α ≃ κ) (he : place e p = q)

namespace Expands

variable {p : OrbitLoop 𝕜 G X ι N} {q : OrbitLoop 𝕜 G X κ N} {r : OrbitLoop 𝕜 G X ρ N}

omit [Fintype N] in
theorem refl (p : OrbitLoop 𝕜 G X ι N) : Expands p p :=
  ⟨_,place_empty p⟩

omit [Fintype N] in
theorem right_block (p : OrbitLoop 𝕜 G X ι N) : Expands p (right κ p) :=
  ⟨Equiv.refl _,relabel_refl _⟩

omit [Fintype N] in
theorem left_block (p : OrbitLoop 𝕜 G X ι N) : Expands p (left κ p) :=
  ⟨_,place_left p⟩

omit [Fintype N] in
theorem trans (hp : Expands p q) (hq : Expands q r) : Expands p r := by
  obtain ⟨e,rfl⟩ := hp
  obtain ⟨f,rfl⟩ := hq
  rename_i α _ _ τ _ _
  refine ⟨((Equiv.sumAssoc ι α τ).symm.trans (Equiv.sumCongr e (Equiv.refl τ))).trans f,?_⟩
  unfold place
  rw [← relabel_trans,← relabel_trans,← show place (Equiv.sumAssoc ι α τ).symm p =
      relabel (Equiv.sumAssoc ι α τ).symm (right (α ⊕ τ) p) from rfl,
    place_assoc,relabel_right]

omit [Fintype N] in
theorem size (h : Expands p q) : Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨e,-⟩ := h
  rw [← Fintype.card_congr e,Fintype.card_sum]
  exact Nat.le_add_right _ _

omit [Fintype N] in
theorem permute {q' : OrbitLoop 𝕜 G X κ N} (h : Expands p q) (h' : Expands p q') :
    ∃ e : κ ≃ κ, relabel e q = q' := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  rename_i α _ _ τ _ _
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  rw [Fintype.card_sum] at he hf
  let d := Fintype.equivOfCardEq (show Fintype.card α = Fintype.card τ by omega)
  use (e.symm.trans (Equiv.sumCongr (Equiv.refl ι) d)).trans f
  unfold place
  rw [← relabel_trans,← relabel_trans,relabel_trans e e.symm,Equiv.self_trans_symm,
    relabel_refl,relabel_right,relabel_refl]

omit [Fintype N] in
theorem equal_after_padding {q' : OrbitLoop 𝕜 G X κ N} (h : Expands p q) (h' : Expands p q') :
    cls (right κ q) = cls (right κ q') := by
  obtain ⟨e,rfl⟩ := h.permute h'
  exact (rename_homotopy (coordinates 𝕜 G e) q).symm.trans
    (Quotient.sound (Rotation.interchange (relabel e q)).symm)

end Expands

end Bost.Telescope

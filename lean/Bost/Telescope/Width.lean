module

public import Definitions.Telescope.Width

public import Bost.Telescope.Suspend

@[expose] public section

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

omit [DecidableEq ι] in
theorem nextSize (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι : Type) [Fintype ι] :
    Fintype.card (Next 𝕜 ι) = Fintype.card ι * (2 * Fintype.card (BI 𝕜)) := by
  rw [Fintype.card_prod,Fintype.card_sum,two_mul,add_mul,mul_add]

theorem width_step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) :
    Fintype.card (Width 𝕜 (a+1)) = 2 * Fintype.card (Next 𝕜 (Width 𝕜 a)) := by
  change Fintype.card (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)) = _
  rw [Fintype.card_sum,two_mul]

theorem width_pos (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.c 𝕜)] (a : ℕ) :
    0 < Fintype.card (Width 𝕜 a) := by
  induction a with
  | zero => exact Fintype.card_pos (α:=Unit)
  | succ a ih =>
    rw [width_step,nextSize]
    have h := Fintype.card_pos (α:=BI 𝕜)
    positivity

omit [DecidableEq ι] in
theorem bound_step {a k : ℕ}
    (h : Fintype.card ι ≤ (k+2) * Fintype.card (Width 𝕜 a)) :
    Fintype.card (Next 𝕜 ι) ≤ (k+1) * Fintype.card (Width 𝕜 (a+1)) := by
  rw [width_step,nextSize,nextSize,← mul_assoc (k+1),← mul_assoc ((k+1)*2)]
  have hk : k + 2 ≤ (k+1)*2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_two]
    exact Nat.add_le_add_right (Nat.le_add_right k k) 2
  exact Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ hk))

abbrev CubeAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :=
  OrbitLoop 𝕜 G X (Width 𝕜 a) (axis 𝕜 j (a+1))

def advance {a : ℕ} (p : CubeAt 𝕜 G X j a) : CubeAt 𝕜 G X j (a+1) :=
  right (Next 𝕜 (Width 𝕜 a)) (susp p)

end Bost.Telescope

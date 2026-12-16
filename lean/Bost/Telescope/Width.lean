import Bost.Telescope.Suspend

/-! # A cofinal sequence of matrix sizes -/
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

/-- The matrix sizes at level `a`. One step takes the product with the Bott class and adds a
reference block of the same size. -/
def Width (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : ℕ → Type
  | 0 => Unit
  | a+1 => Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)

instance widthFinite (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : Fintype (Width 𝕜 a) := by
  induction a with
  | zero => change Fintype Unit; infer_instance
  | succ a ih =>
    letI : Fintype (Width 𝕜 a) := ih
    change Fintype (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

instance widthDec (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : DecidableEq (Width 𝕜 a) := by
  induction a with
  | zero => change DecidableEq Unit; infer_instance
  | succ a ih =>
    letI : DecidableEq (Width 𝕜 a) := ih
    change DecidableEq (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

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
  exact Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ (show k + 2 ≤ (k+1)*2 by omega)))

def fit {ι κ : Type} [Fintype ι] [Fintype κ] (h : Fintype.card ι ≤ Fintype.card κ) :
    ι ⊕ Fin (Fintype.card κ - Fintype.card ι) ≃ κ :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le h])

/-- The loops in the balanced product at level `a`. -/
abbrev CubeAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :=
  OrbitLoop 𝕜 G X (Width 𝕜 a) (axis 𝕜 j (a+1))

/-- The structure map from level `a` to level `a + 1`. -/
def advance {a : ℕ} (p : CubeAt 𝕜 G X j a) : CubeAt 𝕜 G X j (a+1) :=
  right (Next 𝕜 (Width 𝕜 a)) (susp p)

end Bost.Telescope

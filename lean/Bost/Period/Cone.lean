import Bost.Period.Shift

/-! # The map on stable classes defined by aligned tails -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
namespace Bost.Period
open Spec OrHom Telescope GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {j k : ℤ} {r s a b : ℕ}

variable (e : axis 𝕜 j r ≃ axis 𝕜 k s)

theorem value_later (h : a ≤ b) (p : CubeAt 𝕜 G X j (r+a)) :
    value e b (later (Nat.add_le_add_left h r) p) = value e a p := by
  induction b,h using Nat.le_induction with
  | base => rw [later_self]
  | succ b h ih =>
    rw [later_succ (Nat.add_le_add_left h r),value_advance,ih]

theorem later_advance (p : CubeAt 𝕜 G X j a) :
    later (Nat.le_add_left (a+1) r) (Telescope.advance p) =
      Telescope.advance (later (Nat.le_add_left a r) p) := by
  have h : later (Nat.le_succ a) p = Telescope.advance p := by rw [later_succ le_rfl,later_self]
  rw [← h,later_trans]
  exact later_succ (Nat.le_add_left a r) p

variable [NeZero (BottData.d 𝕜)]

theorem later_hom (h : a ≤ b) {p q : CubeAt 𝕜 G X j a} (hp : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (later h p) (later h q) := by
  rw [← element_eq_iff,← transition_element,← transition_element,element_hom a hp]

theorem later_transAt (h : a ≤ b) (i : axis 𝕜 j (a+1)) (l : axis 𝕜 j (b+1))
    (p q : CubeAt 𝕜 G X j a) :
    GenLoop.Homotopic (later h (transAt i p q)) (transAt l (later h p) (later h q)) := by
  rw [← element_eq_iff,element_add,← transition_element,← transition_element,
    ← transition_element,element_add,map_add]

def cone : SeqCone 𝕜 G X j (H 𝕜 G X k) where
  value a p := value e a (later (Nat.le_add_left a r) p)
  hom a := fun h => value_hom e a (later_hom (Nat.le_add_left a r) h)
  join a i p q := by
    let l := Classical.arbitrary (axis 𝕜 j (r+a+1))
    exact (value_hom e a (later_transAt (Nat.le_add_left a r) i l p q)).trans
      (value_trans e a l _ _)
  step a p := by rw [later_advance,value_advance]

theorem cone_high (a : ℕ) (p : CubeAt 𝕜 G X j (r+a)) :
    (cone e).value (r+a) p = value e a p :=
  value_later e (Nat.le_add_left a r) p

variable [NeZero (BottData.c 𝕜)]

def shift : H 𝕜 G X j →+ H 𝕜 G X k := (cone e).lift

theorem canonical_high (a : ℕ) (p : CubeAt 𝕜 G X j (r+a)) :
    shift e (level (r+a) (cls p)) = value e a p :=
  ((cone e).lift_level (r+a) p).trans (cone_high e a p)

end Bost.Period

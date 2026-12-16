import Bost.Period.Reindex

/-! # Aligning the tails of two sequences of Bott suspensions -/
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

/-- Keep the coordinates of every subsequent Bott suspension fixed. -/
def extend : ∀ n : ℕ, axis 𝕜 j (r+n) ≃ axis 𝕜 k (s+n)
  | 0 => e
  | n+1 => Equiv.sumCongr (extend n) (Equiv.refl (B 𝕜))

theorem extend_symm (n : ℕ) : extend e.symm n = (extend e n).symm := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend,extend,ih]
    rfl

def value (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))) : H 𝕜 G X k :=
  level (s+a) (cls (changeAxes (extend e (a+1)) p))

theorem value_hom (a : ℕ) {p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))}
    (h : GenLoop.Homotopic p q) : value e a p = value e a q :=
  congrArg (level (s+a)) (Quotient.sound (preservesHomotopy _ h))

theorem value_trans (a : ℕ) (i : axis 𝕜 j (r+a+1))
    (p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))) :
    value e a (transAt i p q) = value e a p + value e a q := by
  unfold value
  let f := extend e (a+1)
  have he : cls (changeAxes f q) * cls (changeAxes f p) =
      cls (transAt (f i) (changeAxes f p) (changeAxes f q)) := HomotopyGroup.mul_spec (i:=f i)
  rw [preservesTrans,← he,level_mul,add_comm]

theorem value_place {α : Type} [Fintype α] [DecidableEq α] (a : ℕ)
    (w : ι ⊕ α ≃ κ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))) :
    value e a (place w p) = value e a p := by
  unfold value
  rw [changeAxes_place]
  unfold place relabel
  rw [level_rename,level_right]

theorem value_susp (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))) :
    value e (a+1) (susp p) = value e a p :=
  level_susp (s+a) (changeAxes (extend e (a+1)) p)

theorem value_advance (a : ℕ) (p : CubeAt 𝕜 G X j (r+a)) :
    value e (a+1) (Telescope.advance p) = value e a p :=
  (level_right (κ:=Next 𝕜 (Width 𝕜 (r+a))) (j:=k) (s+a+1)
    (susp (changeAxes (extend e (a+1)) p))).trans (value_susp e a p)

end Bost.Period

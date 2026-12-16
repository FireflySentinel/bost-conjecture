import Bost.Period.Cone

/-! # Evaluation in arbitrary matrix size and the inverse shift -/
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
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

/-- Aligned representatives differ only by the indicated change of axes. -/
theorem shift_level (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (r+a+1))) :
    shift e (level (r+a) (cls p)) = value e a p := by
  suffices ∀ (n : ℕ), Fintype.card ι ≤ (n+1) * Fintype.card (Width 𝕜 (r+a)) →
      shift e (level (r+a) (cls p)) = value e a p from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 (r+a))))
  intro n h
  induction n generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 (r+a)) := by simpa using h
    have he := canonical_high e a (place (fit hp) p)
    rw [value_place] at he
    unfold place relabel at he
    rwa [level_rename,level_right] at he
  | succ n ih =>
    rw [← level_susp (r+a) p]
    exact (ih (a+1) (susp p) (bound_step h)).trans (value_susp e a p)

theorem high_ext (r : ℕ) {D : Type*} [AddCommGroup D] {f g : H 𝕜 G X j →+ D}
    (h : ∀ (a : ℕ) (p : CubeAt 𝕜 G X j (r+a)),
      f (level (r+a) (cls p)) = g (level (r+a) (cls p))) : f = g := by
  apply Telescope.ext
  intro a p
  have he := congrArg Telescope.comparison (enter_later (Nat.le_add_left a r) p)
  rw [comparison_enter,comparison_enter] at he
  rw [← he]
  exact h a _

theorem inverse_shift :
    (shift e.symm).comp (shift e) = AddMonoidHom.id (H 𝕜 G X j) := by
  apply high_ext r
  intro a p
  rw [AddMonoidHom.comp_apply,canonical_high,value,shift_level,value,extend_symm,
    inverse,AddMonoidHom.id_apply]

def equivalence : H 𝕜 G X j ≃+ H 𝕜 G X k where
  toFun := shift e
  invFun := shift e.symm
  left_inv x := DFunLike.congr_fun (inverse_shift e) x
  right_inv x := DFunLike.congr_fun (inverse_shift e.symm) x
  map_add' := _root_.map_add _

theorem natural (u : OrHom.Arrow G X Y) :
    (shift e).comp (u.map 𝕜 j) = (u.map 𝕜 k).comp (shift e) := by
  apply high_ext r
  intro a p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,OrHom.Arrow.map_loop,shift_level,
    shift_level,value,value,OrHom.Arrow.map_loop]
  rfl

end Bost.Period

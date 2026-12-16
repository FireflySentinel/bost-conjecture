import Bost.Strict.Orbit
import Bost.Spec.Pad

/-! # Stabilization by a reference block and the unused coordinates -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


def first : ι ⊕ ι → ι := Sum.elim id id

omit [Fintype κ] [DecidableEq ι] in
theorem diag_mul {π : ι → κ} {a b : Mat 𝕜 G ι} (ha : Diag π a) (hb : Diag π b) :
    Diag π (a*b) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : π i = π k
  · rw [hb k j (h ▸ hij),mul_zero]
  rw [ha i k h,zero_mul]

theorem turn_diag {x : Mat 𝕜 G ι} (h : ∀ i j, i ≠ j → x i j = 0) :
    Diag first (turn x) := by
  have hu : Diag first (upper (-x)) := by
    rintro (i|i) (j|j) he
    · exact one_apply_ne he
    · exact neg_eq_zero.mpr (h _ _ he)
    · rfl
    · exact one_apply_ne he
  have hl : Diag first (lower x) := by
    rintro (i|i) (j|j) he
    · exact one_apply_ne he
    · rfl
    · exact h _ _ he
    · exact one_apply_ne he
  exact diag_mul (diag_mul hu hl) hu

theorem rot_entry {p q : Mat 𝕜 G ι} (t : ℝ) (i j : ι ⊕ ι)
    (h : p (first i) (first j) = q (first i) (first j)) :
    rot p q t i j = fromBlocks q 0 0 q i j := by
  rw [← rot_self q t,rot,rot]
  apply Diag.sandwich (turn_diag (by
    intro x y h; rw [Matrix.smul_apply,one_apply_ne h,smul_zero])) (turn_diag (by
    intro x y h; rw [Matrix.neg_apply,Matrix.smul_apply,one_apply_ne h,smul_zero,neg_zero]))
  rintro (x|x) (y|y) hx hy
  · change p x y = q x y
    change x = first i at hx
    change y = first j at hy
    rw [hx,hy,h]
  all_goals rfl

def src (i : Slots (ι ⊕ ι)) := first (shuffle ι i)

theorem move_inactive (y : Idems 𝕜 G Pt ι) (t : I) (i j : Slots (ι ⊕ ι))
    (h : y.val.2 (src i) (src j) = base ι _ (src i) (src j)) :
    (Spec.move y t).val.2 i j = base (ι ⊕ ι) _ i j := by
  have he := congrArg (fun z => z.val.2 i j) (move_base (𝕜:=𝕜) (G:=G) (X:=Pt) (ι:=ι) t)
  refine Eq.trans ?_ he
  change rot y.val.2 (base ι _) t (shuffle ι i) (shuffle ι j) =
    rot (base ι _) (base ι _) t (shuffle ι i) (shuffle ι j)
  rw [rot_self]
  exact rot_entry _ _ _ h

theorem used_move (y : Idems 𝕜 G Pt ι) (t : I) (i : Slots (ι ⊕ ι))
    (h : Used (Spec.move y t).val.2 i) : Used y.val.2 (src i) := by
  obtain ⟨j,h|h⟩ := h
  · exact ⟨src j,Or.inl (h ∘ move_inactive y t i j)⟩
  exact ⟨src j,Or.inr (h ∘ move_inactive y t j i)⟩

end Bost.Coeff

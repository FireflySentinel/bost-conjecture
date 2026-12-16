import Bost.An.Ops.Nested
import Bost.An.Ops.Factors

/-! # The tree of continuations of a fixed history -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr

structure Node (H : Type) where
  v : ℤ → ℝ
  cuts : OpenCuts v
  b : ℤ → H
  tame : Tame b
  l : ℤ
  hl : 0 ≤ l
  c : H

namespace Node
variable {H : Type} {A : Type*} (x : Node H)

def times (r : ℝ) (i : ℤ) := if i ≤ x.l then x.v i else r + ((i-x.l-1 : ℤ):ℝ)
def letters (g : H) (i : ℤ) := if i ≤ x.l then x.b i else g

theorem open_times {r : ℝ} (hr : x.v x.l < r) : OpenCuts (x.times r) := by
  constructor
  · intro i j hij
    rw [times,times]
    split_ifs with hi hj hj
    · exact x.cuts.strict hij
    · have hz : 0 ≤ ((j-x.l-1 : ℤ):ℝ) := by exact_mod_cast (by omega : 0 ≤ j-x.l-1)
      linarith [x.cuts.strict.monotone hi]
    · omega
    exact add_lt_add_right (by exact_mod_cast (by omega : i-x.l-1 < j-x.l-1)) _
  obtain ⟨k,hk⟩ := x.cuts.past
  have he := x.cuts.strict.lt_iff_lt.mp (by linarith : x.v k < x.v 0)
  exact ⟨k,by simpa [times,x.hl,he.le.trans x.hl] using hk⟩

theorem tame_letters (g : H) : Tame (x.letters g) := by
  apply (x.tame.insert x.l).subset
  intro j hj
  by_cases h : j = x.l
  · exact Or.inl h
  right
  change x.b j ≠ x.b (j+1)
  by_cases he : j < x.l
  · simpa only [letters,Set.mem_ofPred_eq,ite_eq_left he.le,ite_eq_left (by omega : j+1 ≤ x.l)] using hj
  simp only [Set.mem_ofPred_eq,letters,ite_eq_right (by omega : ¬ j ≤ x.l),
    ite_eq_right (by omega : ¬ j+1 ≤ x.l),ne_eq,not_true_eq_false] at hj

def advance (g : H) (r : ℝ) := if hr : x.v x.l < r then
  (⟨x.times r,x.open_times hr,x.letters g,x.tame_letters g,x.l+1,
    by have := x.hl; omega,g⟩ : Node H) else x

structure Prefix (x y : Node H) : Prop where
  le : x.l ≤ y.l
  cuts : ∀ i ≤ x.l, y.v i = x.v i
  labels : ∀ i ≤ x.l, y.b i = x.b i

variable {x} {y z : Node H}

theorem Prefix.trans (h : x.Prefix y) (k : y.Prefix z) : x.Prefix z :=
  ⟨h.le.trans k.le,fun i hi => (k.cuts i (hi.trans h.le)).trans (h.cuts i hi),
    fun i hi => (k.labels i (hi.trans h.le)).trans (h.labels i hi)⟩

theorem prefix_advance (g : H) {r : ℝ} (hr : x.v x.l < r) : x.Prefix (x.advance g r) := by
  simp only [advance,dite_eq_left hr]
  exact ⟨by simp,fun i hi => ite_eq_left hi,fun i hi => ite_eq_left hi⟩

variable [Group H]

def tree (p : H → A) : Transition H (Node H) A where
  time x := x.v x.l
  next x := x.advance
  weight x g := p (x.c⁻¹*g)

variable {p : H → A} {m : ℕ}

theorem reach (h : (tree p).Reach m x y) : x.Prefix y ∧ y.l = x.l+m := by
  induction m generalizing x with
  | zero =>
    rw [Transition.Reach] at h
    subst y
    exact ⟨⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | succ n ih =>
    rw [Transition.Reach] at h
    obtain ⟨g,t,ht,h⟩ := h
    obtain ⟨hp,he⟩ := ih h
    have ht' : x.v x.l < t := ht
    refine ⟨(prefix_advance g ht').trans hp,?_⟩
    change y.l = (x.advance g t).l + n at he
    simp only [advance,dite_eq_left ht'] at he
    omega

end Node
end Bost.An.Ops

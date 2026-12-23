module

public import Bost.An.Rows.Alphabet
public import Bost.An.Ops.History

@[expose] public section

noncomputable section

namespace Bost.An.Rows
open Kernel Ops
variable {H : Type*} [Group H] {m : ℕ}

def walk (g : Fin (m+1) → H) (k : ℕ) := ((List.ofFn g).take k).prod
def endPt (g : Fin (m+1) → H) := (List.ofFn g).prod

@[simp] theorem walk_zero (g : Fin (m+1) → H) : walk g 0 = 1 := by simp [walk]

theorem walk_step (g : Fin (m+1) → H) (i : Fin (m+1)) :
    walk g (i.val+1) = walk g i.val * g i := by
  have h : i.val < (List.ofFn g).length := by simpa using i.isLt
  rw [walk,List.take_succ_eq_append_getElem h,List.prod_append]
  simp only [List.getElem_ofFn,List.prod_singleton,walk]

theorem walk_end (g : Fin (m+1) → H) {k : ℕ} (h : m+1 ≤ k) :
    walk g k = endPt g := by
  rw [walk,List.take_of_length_le (by simpa using h)]
  rfl

def time (t : Fin m → ℝ) (i : ℤ) :=
  if i ≤ 0 then (i:ℝ) else
  if h : (i-1).toNat < m then t ⟨(i-1).toNat,h⟩ else 9

@[simp] theorem time_zero (t : Fin m → ℝ) : time t 0 = 0 := by simp [time]
@[simp] theorem time_pos (t : Fin m → ℝ) (i : Fin m) : time t (pos i) = t i := by
  simp [time,pos,show ¬ (i.val:ℤ)+1 ≤ 0 by omega]

def extendT (v : ℤ → ℝ) (u : Fin m → ℝ) (i : ℤ) :=
  if i ≤ 0 then v i - v 0 else if i ≤ m then time u i else (i:ℝ) + 10

def extendB (x : History H) (k : H) (q : Fin m → H) (i : ℤ) :=
  if i ≤ 0 then x.b i else walk (Fin.cons k q) i.toNat

variable {x : History H} {k : H} {q : Fin m → H} {i : ℤ}

theorem extendB_tail (hi : (m:ℤ) < i) : extendB x k q i = extendB x k q (i+1) := by
  rw [extendB,extendB,ite_eq_right (by omega : ¬i ≤ 0),ite_eq_right (by omega : ¬i+1 ≤ 0),
    walk_end _ (by omega),walk_end _ (by omega)]

theorem extendB_tame (x : History H) (k : H) (q : Fin m → H) : Tame (extendB x k q) := by
  apply (x.tame.toFinset ∪ Finset.Icc 0 (m:ℤ) : Finset ℤ).finite_toSet.subset
  intro i h
  change extendB x k q i ≠ extendB x k q (i+1) at h
  by_cases hi : i < 0
  · exact Finset.mem_union_left _ (x.tame.mem_toFinset.mpr
      (show x.b i ≠ x.b (i+1) by
        simpa only [extendB,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ 0 by omega)] using h))
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr
      ⟨not_lt.mp hi,le_of_not_gt fun e => h (extendB_tail e)⟩)

end Bost.An.Rows

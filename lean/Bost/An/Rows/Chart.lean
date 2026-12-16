import Bost.An.Rows.Scale
import Bost.An.Ops.Window

/-! # Cut coordinates before and after an itinerary -/

noncomputable section
namespace Bost.An.Rows
open Kernel Ops
variable {H : Type} [Group H] {m : ℕ}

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

def Interior (t : Fin m → ℝ) := t ∈ simplex m ∧ StrictMono t ∧ ∀ i, 0 < t i

structure Chart (H : Type) where
  m : ℕ
  g : Fin (m+1) → H
  J : Finset ℤ
  sub : J ∈ choices m

namespace Chart

def origin (H : Type) [Group H] : Chart H :=
  ⟨0,fun _ => 1,∅,by simp⟩

variable (x : Chart H)

def b (i : ℤ) := (endPt x.g)⁻¹ * walk x.g (max 1 (min i 0 + x.m).toNat)

def v (t : Fin x.m → ℝ) (i : ℤ) :=
  if 0 ≤ i then (0:ℝ) else
  if i + x.m ≤ 0 then ((i+x.m:ℤ):ℝ) - 10
  else time t (i+x.m) - time t x.m

def mark : Finset ℤ := x.J.image (· - (x.m:ℤ))

def path (g : Fin (m+1) → H) (i : ℤ) :=
  if i ≤ 0 then x.b i else walk g i.toNat

def clock (t : Fin x.m → ℝ) (u : Fin m → ℝ) (i : ℤ) :=
  if i ≤ 0 then x.v t i else time u i

def entry (x : Chart H) (p : Piece) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (t : Fin x.m → ℝ) (g : Fin (m+1) → H) (J : Finset ℤ) (u : Fin m → ℝ) :=
  Rows.coeff p C L n ρ ζ (x.clock t u) (x.path g) m x.mark J

omit [Group H] in
theorem old : ∀ i ∈ x.mark, i < 0 := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  exact sub_neg.mpr (Finset.mem_Ioo.mp (mem_choices.mp x.sub hk)).2

theorem tame : Tame x.b := by
  refine (Set.finite_Icc (-(x.m:ℤ)) 0).subset ?_
  intro i hi
  by_contra hh
  change x.b i ≠ x.b (i+1) at hi
  simp only [Set.mem_Icc] at hh
  apply hi
  unfold b
  congr 2
  omega

theorem tame_path (g : Fin (m+1) → H) : Tame (x.path g) := by
  refine (x.tame.union (Set.finite_Icc 0 (m:ℤ))).subset ?_
  intro i hi
  change x.path g i ≠ x.path g (i+1) at hi
  by_cases hi' : i < 0
  · left
    change x.b i ≠ x.b (i+1)
    simpa only [path,ite_eq_left hi'.le,ite_eq_left (show i+1 ≤ 0 by omega)] using hi
  right
  rw [Set.mem_Icc]
  by_contra hh
  apply hi
  rw [path,path,ite_eq_right (by omega : ¬i ≤ 0),ite_eq_right (by omega : ¬i+1 ≤ 0),
    walk_end _ (by omega),walk_end _ (by omega)]

omit [Group H] in
@[simp] theorem v_zero (t : Fin x.m → ℝ) : x.v t 0 = 0 := by simp [v]
omit [Group H] in
@[simp] theorem clock_zero (t : Fin x.m → ℝ) (u : Fin m → ℝ) : x.clock t u 0 = 0 := by
  simp [clock]

omit [Group H] in
theorem clock_nonneg (t : Fin x.m → ℝ) (u : Fin m → ℝ) {i : ℤ} (hi : 0 ≤ i) :
    x.clock t u i = time u i := by
  rcases hi.eq_or_lt with rfl|h
  · simp
  exact ite_eq_right (by omega)

theorem path_first (g : Fin (m+1) → H) : x.path g 1 = g 0 := by
  rw [path,ite_eq_right (by norm_num)]
  simpa using walk_step g 0

theorem path_end (g : Fin (m+1) → H) : x.path g ((m:ℤ)+1) = endPt g := by
  rw [path,ite_eq_right (by omega)]
  exact walk_end _ (by omega)

theorem path_step (g : Fin (m+1) → H) (i : Fin m) :
    x.path g (pos i+1) = x.path g (pos i) * g i.succ := by
  have h : 0 < pos i := (Finset.mem_Ioc.mp (mem_future i)).1
  rw [path,path,ite_eq_right (by omega : ¬pos i+1 ≤ 0),ite_eq_right (by omega : ¬pos i ≤ 0)]
  rw [show (pos i+1).toNat = i.succ.val+1 by simp only [pos,Fin.val_succ]; omega,
    show (pos i).toNat = i.succ.val by simp only [pos,Fin.val_succ]; omega]
  exact walk_step g i.succ

end Chart
end Bost.An.Rows

import Bost.An.Rows.CompareR

noncomputable section
open scoped ContDiff
namespace Bost.An.Rows
open Ops Kernel Gr
variable {H : Type} [Group H] {m : ℕ} {x y : History H} {v w : ℤ → ℝ}
  {c d k : H} {q : Fin m → H} {u : Fin m → ℝ} {i l : ℤ}

def extendT (v : ℤ → ℝ) (u : Fin m → ℝ) (i : ℤ) :=
  if i ≤ 0 then v i - v 0 else if i ≤ m then time u i else (i:ℝ) + 10

def extendB (x : History H) (k : H) (q : Fin m → H) (i : ℤ) :=
  if i ≤ 0 then x.b i else walk (Fin.cons k q) i.toNat

theorem extendT_open (hv : Ordered v) (hu : Interior u) : OpenCuts (extendT v u) := by
  obtain ⟨j,hj,hv'⟩ := hv.past
  refine ⟨strictMono_int_of_lt_succ fun i => ?_,j,by simp [extendT,hj]; linarith⟩
  by_cases hi : i+1 ≤ 0
  · simp only [extendT,ite_eq_left hi,ite_eq_left (show i ≤ 0 by omega),sub_lt_sub_iff_right]
    simpa using hv.inc (i+1) hi
  by_cases hm : i+1 ≤ m
  · rw [extendT,extendT,ite_eq_right hi,ite_eq_left hm]
    let a : Fin m := ⟨i.toNat,by omega⟩
    have ea : i+1 = pos a := by simp only [pos,a]; omega
    rw [ea,time_pos]
    by_cases he : i = 0
    · simp [he,hu.2.2 a]
    let b : Fin m := ⟨(i-1).toNat,by omega⟩
    have eb : i = pos b := by simp only [pos,b]; omega
    rw [ite_eq_right (by omega : ¬i ≤ 0),ite_eq_left (by omega : i ≤ (m:ℤ)),eb,time_pos]
    exact hu.2.1 (show b < a by simp only [a,b,Fin.mk_lt_mk]; omega)
  rw [extendT,extendT,ite_eq_right hi,ite_eq_right hm]
  have hn : 0 ≤ (i:ℝ) := by exact_mod_cast (by omega : 0 ≤ i)
  split_ifs with h h'
  · rw [show i = 0 by omega]; norm_num
  · push_cast; linarith [time_bound u hu.1 i]
  · push_cast; linarith

theorem extendT_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℤ → ℝ} (hv : ∀ i, ContDiff ℝ ∞ fun z => V z i) (i : ℤ) :
    ContDiff ℝ ∞ (fun z : E × (Fin m → ℝ) => extendT (V z.1) z.2 i) := by
  unfold extendT time
  split_ifs
  · exact ((hv i).sub (hv 0)).comp contDiff_fst
  all_goals fun_prop

theorem extendB_tail (hi : (m:ℤ) < i) : extendB x k q i = extendB x k q (i+1) := by
  rw [extendB,extendB,ite_eq_right (by omega : ¬i ≤ 0),ite_eq_right (by omega : ¬i+1 ≤ 0),
    walk_end _ (by omega),walk_end _ (by omega)]

theorem extendB_jump (h : extendB x k q i ≠ extendB x k q (i+1)) :
    i ∈ x.cuts ∪ Finset.Icc 0 (m:ℤ) := by
  by_cases hi : i < 0
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (x.tame.mem_toFinset.mpr
      (show x.b i ≠ x.b (i+1) by simpa [extendB,hi.le,show i+1 ≤ 0 by omega] using h)))
  exact Finset.mem_union_right _ (Finset.mem_Icc.mpr
    ⟨not_lt.mp hi,le_of_not_gt fun e => h (extendB_tail e)⟩)

theorem extendB_tame (x : History H) (k : H) (q : Fin m → H) : Tame (extendB x k q) :=
  (x.cuts ∪ Finset.Icc 0 (m:ℤ) : Finset ℤ).finite_toSet.subset fun _ h => extendB_jump h

theorem walk_cons (k : H) (q : Fin m → H) {n : ℕ} (hn : 0 < n) :
    walk (Fin.cons k q) n = k * ((List.ofFn q).take (n-1)).prod := by
  cases n with
  | zero => omega
  | succ n => simp [walk,List.ofFn_succ]

theorem extend_compare (hn : Ops.Near x y c d v w l) (hu : Interior u) (r : H) (q : Fin m → H) :
    Compare (extendB x (c*r) q) (extendB y (d*r) q) c d (extendT v u) (extendT w u) l m := by
  have hp := hn.past
  have hp' := hn.past'
  unfold Early at hp hp'
  refine ⟨⟨extendB_tame _ _ _,fun _ h => extendB_tail h,
    (extendT_open hn.left hu).strict.monotone.comp (monotone_id.min monotone_const)⟩,
    ⟨extendB_tame _ _ _,fun _ h => extendB_tail h,
    (extendT_open hn.right hu).strict.monotone.comp (monotone_id.min monotone_const)⟩,
    hn.neg,by omega,?_,?_,?_,?_⟩
  · simp [Early,extendT,hn.neg.le]; linarith
  · simp [Early,extendT,hn.neg.le]; linarith
  · intro j hj _
    by_cases hj' : j ≤ 0
    · simp [extendT,hj',hn.times j hj hj',hn.now]
    simp [extendT,hj']
  intro j hj _
  by_cases hj' : j ≤ 0
  · simpa [extendB,hj'] using hn.letters j hj hj'
  simp [extendB,hj',walk_cons _ _ (show 0 < j.toNat by omega),mul_assoc]

end Bost.An.Rows

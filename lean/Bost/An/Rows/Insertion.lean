import Bost.An.Rows.Supported

/-! # Inserting a zero-length letter in the past -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr

def collapse (k : ℤ) : Reidx := (Reidx.shift 1).comp (Reidx.degen k)

theorem collapse_apply (k i : ℤ) : collapse k i = if i < k then i+1 else i := by
  simp only [collapse,Reidx.comp_apply,Reidx.shift_apply,Reidx.degen_apply]
  split <;> omega

@[simp] theorem collapse_of_ge {k i : ℤ} (h : k ≤ i) : collapse k i = i := by
  rw [collapse_apply,ite_eq_right (not_lt.mpr h)]

theorem collapse_pre {k i : ℤ} (hk : k ≤ 0) : collapse k i ≤ 0 ↔ i ≤ 0 := by
  rw [collapse_apply]; split <;> omega

theorem collapse_old {k : ℤ} (hk : k ≤ 0) {I J : Finset ℤ}
    (h : ∀ i ∈ I, i ≤ 0) (hj : J ∈ (collapse k).lifts I) : ∀ j ∈ J, j ≤ 0 := by
  intro j h'
  exact (collapse_pre hk).mp (h _ (by
    rw [← (Reidx.mem_lifts.mp hj).2]; exact Finset.mem_image_of_mem _ h'))

variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {C : Conn H} {x y : History H} {F : State H A} {k : ℤ}

structure Inserted (x y : History H) (k : ℤ) : Prop where
  old : k ≤ 0
  before : ∀ i, i < k → y.b i = x.b (i+1)
  after : ∀ i, k < i → i ≤ 0 → y.b i = x.b i

namespace Inserted

omit [Group H] in
theorem last (x : History H) (g : H) : Inserted x (x.next g) 0 := by
  refine ⟨le_rfl,fun i hi => ?_,fun _ hi hi' => False.elim (hi.not_ge hi')⟩
  simp [History.next,History.extend,hi]

variable (h : Inserted x y k)
include h

omit [Group H] in
theorem next (g : H) : Inserted (x.next g) (y.next g) (k-1) := by
  have hk := h.old
  constructor
  · omega
  · intro i hi
    simp [History.next,History.extend,show i < 0 by omega,show i+1 < 0 by omega,
      h.before (i+1) (by omega)]
  intro i hi hi'
  by_cases e : i = 0
  · subst i; simp [History.next,History.extend]
  simp [History.next,History.extend,h.after (i+1) (by omega) (by omega)]

omit [Group H] in
theorem extend (g : H) :
    y.extend g = insB k (y.b k) (fun j => (x.extend g) (j+1)) := by
  have hk := h.old
  funext i
  rcases lt_trichotomy i k with hi|rfl|hi
  · simp [insB,hi,History.extend,show i ≤ 0 by omega,show i+1 ≤ 0 by omega,h.before i hi]
  · simp [insB,History.extend,hk]
  simp only [insB,ite_eq_right hi.not_gt,ite_eq_right hi.ne',sub_add_cancel,History.extend]
  split
  · exact h.after i hi (by assumption)
  · rfl

theorem compatible (C : Conn H) (g : H) :
    C.Compatible (x.extend g) (y.extend g) (collapse k) := by
  have h₁ := C.shift_compatible (x.tame_extend g) 1 1
  simp only [one_mul] at h₁
  have h₂ := C.face_compatible h₁.tame' k (y.b k)
  rw [← h.extend g] at h₂
  refine ⟨h₁.tame,h₂.tame',?_⟩
  intro v t j
  change (∑ i ∈ ((Reidx.shift 1).fib j).biUnion (Reidx.degen k).fib,
    C.a ((v ∘ Reidx.shift 1) ∘ Reidx.degen k) (y.extend g) t i) = _
  rw [Finset.sum_biUnion]
  · simp_rw [h₂.coeff,h₁.coeff]
  intro i _ j _ hn
  exact Finset.disjoint_left.mpr fun l hl hl' => hn
    ((((Reidx.degen k).mem_fib _ _).mp hl).symm.trans (((Reidx.degen k).mem_fib _ _).mp hl'))

theorem form (C : Conn H) {v : ℤ → ℝ} (hv : Ordered v) :
    pull (collapse k) (C.form y.b 0) v = C.form x.b 0 v := by
  have hy : y.extend (y.b 0) = y.b := by
    funext i
    by_cases e : i ≤ 0
    · simp [History.extend,e]
    simp [History.extend,e,y.tail i (by omega)]
  have he := congrFun ((h.compatible C (y.b 0)).form 0) v
  rw [hy,collapse_of_ge h.old,hv.form] at he
  exact he

end Inserted

def Faces (F : State H A) := ∀ {x y : History H} {k}, Inserted x y k →
  ∀ c v, Ordered v → ∀ I, (∀ i ∈ I, i ≤ 0) → pull (collapse k) (F y c) v I = F x c v I

end Bost.An.Ops

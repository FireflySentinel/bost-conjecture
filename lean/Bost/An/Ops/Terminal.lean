import Bost.An.Ops.Itinerary

/-! # Terminal columns of a relative state in absolute cut coordinates -/

noncomputable section
namespace Bost.An.Ops
open Gr Kernel Function
variable {H : Type} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def Column.move (l : ℤ) (J : Column) := J.val.image (· + l)

theorem terminal_shift (l : ℤ) (J : Column) :
    terminal l (J.move l) = push (Reidx.shift l) (terminal 0 J.val) := by
  let e : ℤ ↪ ℤ := ⟨fun i => i+l,add_left_injective l⟩
  have h : J.move l = J.val.map e := by rw [Finset.map_eq_image]; rfl
  have hs : (J.val.sort (· ≤ ·)).map e = (J.move l).sort (· ≤ ·) := by
    rw [h]
    exact Finset.map_sort _ _ _ _ (fun a _ b _ => by simp [e])
  rw [terminal,terminal,← hs,map_list_prod]
  simp [List.map_map,e,Function.comp_def]

theorem terminal_mul {f : Gr A} {l : ℤ} {I : Finset ℤ} {w : Column → A}
    (h : ∀ K ⊆ I, HasSum (fun J => terminal l (J.move l) K • w J) (f K)) (a : Gr ℝ) :
    HasSum (fun J => (a * terminal l (J.move l)) I • w J)
      ((mapHom (algebraMap ℝ A) a * f) I) := by
  simp only [Gr.mul_apply,Gr.mapHom_apply,Finset.sum_smul]
  apply hasSum_sum
  intro K hK
  have hs := ((h (I \ K) Finset.sdiff_subset).mul_left (algebraMap ℝ A (a K))).const_smul
    ((-1 : ℤ)^Gr.inv K (I \ K))
  refine hs.congr_fun fun J => ?_
  rw [smul_assoc,mul_smul,Algebra.smul_def (R := ℝ) (a K)]

variable [Group H] [CompleteSpace A]
namespace space

variable {C : Conn H} {p : H → A}

def colRow (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ) (l : ℤ) (hv : Before v l)
    (c : H) (J : Column) : Row H :=
  (Row.atCut b hb v l hv c ∅ (by simp)).atZero J

theorem columns (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (l : ℤ) (hv : Before v l) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) :
    HasSum (fun J : Column => terminal l (J.move l) I •
        (cut (v l) • u.val.val (colRow b hb v l hv c J)))
      ((rep u.val).atCut b hb l c v I) := by
  rw [State.atCut_apply _ _ _ _ _ hv _ _ hI,(test u.val).read]
  refine (ext_apply u (Row.atCut b hb v l hv c I hI)).congr_fun fun J => ?_
  rw [terminal_shift,push_shift_apply,← mul_smul,mul_comm]
  simp only [colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,zero_add]

theorem entry_sum (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (hv : Before v m) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (a : Gr ℝ) :
    HasSum (fun J : Column => entry a m I (J.move m) •
        (cut (v m) • u.val.val (colRow b hb v m hv c J)))
      ((-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) a *
        (rep u.val).atCut b hb m c v) (I ∪ future m))) := by
  simp only [entry,mul_smul]
  apply HasSum.const_smul
  apply terminal_mul
  intro K hK
  apply columns
  intro i hi
  rcases Finset.mem_union.mp (hK hi) with h|h
  · exact (hI _ h).le.trans (by simp)
  exact (Finset.mem_Ioc.mp h).2

theorem center_before {v : ℤ → ℝ} {l : ℤ} (h : Before v l) :
    Before (fun i => v i - v l) l := by
  constructor
  · intro i hi
    exact sub_lt_sub_right (h.inc i hi) _
  obtain ⟨j,hj,hv⟩ := h.past
  refine ⟨j,hj,?_⟩
  simp only [Function.comp_apply,Reidx.shift_apply] at hv ⊢
  linarith

def centered (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (c : H) := (rep u.val).atCut b hb m c (fun i => v i - v m)

theorem relative_entry_sum (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (hv : Before v m) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (a : Gr ℝ) :
    HasSum (fun J : Column => entry a m I (J.move m) • u.val.val (colRow b hb v m hv c J))
      ((-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) a *
        centered u b hb v m c) (I ∪ future m))) := by
  have h := entry_sum u b hb _ m (center_before hv) c I hI a
  refine h.congr_fun fun J => ?_
  simp only [sub_self,cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul]
  congr 2
  simp only [colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,
    zero_add,sub_self,sub_zero]

end space
end Bost.An.Ops

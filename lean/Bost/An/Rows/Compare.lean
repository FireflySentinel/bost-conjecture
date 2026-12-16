import Bost.An.Rows.Near

/-! # Equality of transport over equal recent histories -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {x y : History H} {c d : H} {l m : ℤ}
  {v w : ℤ → ℝ} {b b' : ℤ → H}

structure Visit (b : ℤ → H) (v : ℤ → ℝ) (m : ℤ) : Prop where
  tame : Tame b
  tail : ∀ i, m < i → b i = b (i+1)
  mono : Monotone fun i => v (min i m)

structure Compare (b b' : ℤ → H) (c d : H) (v w : ℤ → ℝ) (l m : ℤ) : Prop where
  left : Visit b v m
  right : Visit b' w m
  neg : l < 0
  pos : 0 ≤ m
  past : Early v l
  past' : Early w l
  times : ∀ i, l < i → i ≤ m → v i = w i
  letters : ∀ i, l < i → i ≤ m → c⁻¹ * b i = d⁻¹ * b' i

namespace Visit
variable (h : Visit b v m)
include h

omit [Group H] in
theorem le {i j : ℤ} (hi : i ≤ j) (hj : j ≤ m) : v i ≤ v j := by
  simpa only [min_eq_left hj,min_eq_left (hi.trans hj)] using h.mono hi

theorem trim (C : Conn H) (s : ℝ) (i : ℤ) :
    C.a v b s i = C.a (fun j => v (min j m)) b s i :=
  C.irrel _ _ _ _ _ fun j hj => by
    rw [min_eq_left (le_of_not_gt fun h' => hj (h.tail _ h'))]

theorem zero (C : Conn H) {s : ℝ} {i : ℤ} (hi : i ≤ m)
    (ho : v i ∉ Set.Ioo (s-7/8) (s-1/8)) : C.a v b s i = 0 := by
  rw [h.trim]
  exact C.window _ _ _ _ h.tame h.mono (by simpa [hi] using ho)

omit h in
theorem translated (h : Tame b) (c : H) : Tame fun i => c⁻¹ * b i :=
  Set.Finite.subset h fun _ hn he => hn (congrArg (c⁻¹ * ·) he)

end Visit

namespace Compare
variable (h : Compare b b' c d v w l m)
include h

theorem coeff (C : Conn H) {s : ℝ} (hs : s ∈ Set.Icc (v 0) (v m)) (i : ℤ) :
    C.a v b s i = C.a w b' s i := by
  have hn := h.neg
  have hm := h.pos
  have ht := h.times 0 hn hm
  have ht' := h.times m (hn.trans_le hm) le_rfl
  have ha : v l ≤ s-7/8 := by have := h.past; unfold Early at this; linarith [hs.1]
  have hb : w l ≤ s-7/8 := by have := h.past'; unfold Early at this; linarith [hs.1]
  by_cases e : i ≤ l
  · have hk : i ≤ m := by omega
    rw [h.left.zero C hk (fun e' => e'.1.not_ge
        ((h.left.le e (by omega)).trans ha)),
      h.right.zero C hk (fun e' => e'.1.not_ge ((h.right.le e (by omega)).trans hb))]
  by_cases f : i < m
  · rw [h.left.trim,h.right.trim,← C.left _ _ _ _ c⁻¹,← C.left _ b' _ _ d⁻¹]
    refine C.loc _ _ _ _ _ l m (Visit.translated h.left.tame _)
      (Visit.translated h.right.tame _) h.left.mono h.right.mono ?_ ?_ ?_ ?_ ?_
      h.letters i (by omega) f
    · simpa [min_eq_left (by omega : l ≤ m)] using ha
    · simpa [min_eq_left (by omega : l ≤ m)] using hb
    · simp; linarith [hs.2]
    · simp; linarith [hs.2]
    intro j hj hj'
    simpa [min_eq_left hj'.le] using h.times j hj hj'.le
  rcases eq_or_lt_of_le (not_lt.mp f) with rfl|h'
  · rw [h.left.zero C le_rfl (fun e' => by linarith [hs.2,e'.2]),
      h.right.zero C le_rfl (fun e' => by linarith [hs.2,e'.2])]
  rw [C.jump _ _ _ _ (h.left.tail i h'),C.jump _ _ _ _ (h.right.tail i h')]

theorem form (C : Conn H) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m) :
    C.form b i v = C.form b' i w := by
  have he := h.coeff C (s:=v i) ⟨h.left.le hi hi',h.left.le hi' le_rfl⟩
  unfold Conn.form Conn.endpoint
  simp only [Conn.theta,he,← h.times i (h.neg.trans_le hi) hi']

theorem logZ (C : Conn H) {i j : ℤ} (hi : 0 ≤ i) (hj : i ≤ j) (hj' : j ≤ m) :
    C.logZ b i j v = C.logZ b' i j w := by
  rw [Conn.logZ,Conn.logZ,← h.times _ (h.neg.trans_le hi) (hj.trans hj'),
    ← h.times _ ((h.neg.trans_le hi).trans_le hj) hj']
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (h.left.le hj hj')] at hs
  have he := h.coeff C (s:=s) ⟨(h.left.le hi (hj.trans hj')).trans hs.1,
    hs.2.trans (h.left.le hj' le_rfl)⟩
  simp only [Conn.theta,he]

end Compare

omit [Group H] in
theorem Ordered.visit (x : History H) (hv : Ordered v) : Visit x.b v 0 :=
  ⟨x.tame,fun i hi => by rw [x.tail i hi.le,x.tail (i+1) (by omega)],hv.mono⟩

theorem Near.compare (h : Near x y c d v w l) : Compare x.b y.b c d v w l 0 :=
  ⟨h.left.visit x,h.right.visit y,h.neg,le_rfl,h.past,h.past',h.times,h.letters⟩

end Bost.An.Ops

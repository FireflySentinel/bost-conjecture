import Bost.An.Ops.Support

/-! # Prefix invariance for the elementary factors -/
noncomputable section
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {x y : Node H} (C : Conn H)

theorem Node.Prefix.coeff (h : x.Prefix y) {s : ℝ} (hs : s ∈ Set.Icc (x.v 0) (x.v x.l))
    (i : ℤ) : C.a y.v y.b s i = C.a x.v x.b s i := by
  have hsy : s ∈ Set.Icc (y.v 0) (y.v x.l) := by rwa [h.cuts _ x.hl,h.cuts _ le_rfl]
  rw [y.cuts.coeff C y.tame (tame_past x.tame x.l)
      (fun i hi => by rw [h.labels i hi,past,min_eq_left hi]) hsy,
    x.cuts.coeff C x.tame (tame_past x.tame x.l)
      (fun i hi => by rw [past,min_eq_left hi]) hs]
  apply C.irrel
  intro j hj
  by_cases hi : j ≤ x.l
  · exact h.cuts _ hi
  simp only [past,min_eq_right (by omega : x.l ≤ j),min_eq_right (by omega : x.l ≤ j+1),
    ne_eq,not_true_eq_false] at hj

theorem Node.Prefix.logZ (h : x.Prefix y) {l r : ℤ}
    (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ x.l) :
    C.logZ y.b l r y.v = C.logZ x.b l r x.v := by
  rw [Conn.logZ,Conn.logZ,h.cuts _ hm,h.cuts _ (hr.trans hm)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (x.cuts.strict.monotone hr)]
  intro s hs
  have h' := funext (h.coeff C (s := s)
    ⟨(x.cuts.strict.monotone hl).trans hs.1,hs.2.trans (x.cuts.strict.monotone hm)⟩)
  simp only [Conn.theta,h']

theorem Node.Prefix.z (h : x.Prefix y) {l r : ℤ}
    (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ x.l) :
    C.z y.b l r y.v = C.z x.b l r x.v := by rw [Conn.z,Conn.z,h.logZ C hl hr hm]

theorem past_form {l : ℤ} (hl : 0 ≤ l) : PastForm (fun b => C.form b l) l := by
  intro x hx
  dsimp only
  constructor
  · intro I hn i hi
    by_contra h
    apply hn
    rw [Conn.form,oneForm_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · rename_i hj
      obtain rfl : i = j := Finset.mem_singleton.mp (hj ▸ hi)
      rw [Conn.endpoint,ite_eq_right (by omega : l ≠ i),add_zero]
      apply C.window _ _ _ _ x.tame x.cuts.strict.monotone
      intro he
      linarith [he.2,x.cuts.strict (show l < i by omega)]
    rfl
  intro y h
  have ha := funext (h.coeff C (s := x.v l)
    ⟨x.cuts.strict.monotone hl,x.cuts.strict.monotone hx⟩)
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint,h.cuts _ hx,Conn.theta,ha]

theorem past_H {l : ℤ} (hl : 0 ≤ l) : PastForm (fun b v => C.omega b l v - 1) l := by
  intro x hx
  obtain ⟨h,e⟩ := (past_form C hl).d x hx
  exact ⟨h.sub (Within.one _),fun y hy => congrArg (· - 1) (e y hy)⟩

theorem past_y {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) : PastForm (fun b => C.y b l r) r := by
  have h : PastForm (fun b v => scalar (C.logZ b l r v)) r :=
    fun _ hm => ⟨Within.scalar _ _,fun _ h => congrArg scalar (h.logZ C hl hr hm)⟩
  intro x hx
  have h₁ := past_form C hl x (hr.trans hx)
  have h₂ := past_form C (hl.trans hr) x hx
  have h₃ := h.d x hx
  dsimp only
  rw [C.y_eq x.tame]
  refine ⟨(h₂.1.sub h₁.1).sub h₃.1,?_⟩
  intro y hy
  dsimp only at h₁ h₂ h₃
  rw [C.y_eq y.tame,h₁.2 y hy,h₂.2 y hy,h₃.2 y hy]

end Bost.An.Ops

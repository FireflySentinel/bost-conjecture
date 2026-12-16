import Bost.An.Conn.RawGain

/-! # A common loss exponent for all curvature tolerances -/
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix}
  {p : Par L f} {n : ℕ} {γ : ℝ}

structure Fix.Good (f : Fix) (γ : ℝ) : Prop where
  pos : 0 < γ
  width : 40000 * γ ≤ f.width
  small : 60 * f.εs + 304 * CW ^ 2 * f.δs ^ 2 ≤ γ/90

theorem exists_good {C : ℝ} (hC : 0 < C) : ∃ (f : Fix) (γ : ℝ), f.C₀ = C ∧ f.Good γ := by
  let D := 1 + 2 * Cmu 1
  have hD : 1 ≤ D := by unfold D; linarith [Cmu_nonneg 1]
  have hD' : 0 < D := by linarith
  have hW : 0 < CW := by linarith [CW_one]
  let δ : ℝ := min (1/100) (1 / (304 * 180 * 800000 * D * CW ^ 2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/100 := min_le_left _ _
  let γ := δ/(800000 * D)
  have hg : 0 < γ := by unfold γ; positivity
  let ε : ℝ := min (1/1000) (γ / 10800)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1/1000 := min_le_left _ _
  let f : Fix := ⟨δ,ε,C,14,hδ,hδ',hε,hε',hC,by norm_num⟩
  refine ⟨f,γ,rfl,hg,?_,?_⟩
  · change 40000 * γ ≤ min (1/16) (0.08/(1+(δ/2)⁻¹*Cmu 1))
    have hm := Cmu_nonneg 1
    unfold γ
    apply le_min
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      field_simp
      unfold D
      linarith
  · have he : ε ≤ γ / 10800 := min_le_right _ _
    have hs : 304 * CW ^ 2 * δ ^ 2 ≤ γ / 180 := by
      have hh : δ ≤ 1 / (304 * 180 * 800000 * D * CW ^ 2) := min_le_right _ _
      unfold γ
      field_simp at hh ⊢
      linarith
    change 60 * ε + 304 * CW ^ 2 * δ ^ 2 ≤ γ/90
    linarith

namespace Par.Adm
theorem work_bound (hn : p.Adm n) (hf : f.Good γ) {v : ℤ → ℝ} {b : ℤ → H}
    (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    p.loss n v b s - γ/90 ≤ p.lagWork n v b s :=
  (sub_le_sub_left hf.small _).trans (hn.work_lower hb hv s)

theorem transport_move (hn : p.Adm n) (hf : f.Good γ) {v : ℤ → ℝ} {b : ℤ → H}
    (hb : Tame b) (hv : Monotone v) {a c : ℝ} (hac : a ≤ c) (h₉ : c ≤ a+9) :
    (∫ s in a..c, hn.conn.theta v b s) ≤ γ * n / 10 -
      1/9 * (n:ℝ) ^ (9/8 : ℝ) * ∑ᶠ o, (p.Yq n v b a o - p.Yq n v b c o) ^ 2 :=
  hn.transport_move_of_work hb v hf.pos.le hac h₉ fun t _ => by
    linarith [hn.work_bound hf hb hv t, hn.loss_nonneg hb hv t]

theorem transport (hn : p.Adm n) (hf : f.Good γ) {v : ℤ → ℝ} {b : ℤ → H}
    (hb : Tame b) (hv : Monotone v) {a c : ℝ} (hac : a ≤ c) (h₉ : c ≤ a+9) :
    (∫ s in a..c, hn.conn.theta v b s) ≤ γ * n / 10 :=
  (hn.transport_move hf hb hv hac h₉).trans
    (sub_le_self _ (mul_nonneg (by positivity) (finsum_nonneg fun _ => sq_nonneg _)))

theorem transport_bad (hn : p.Adm n) (hf : f.Good γ) {v : ℤ → ℝ} {b : ℤ → H}
    (hb : Tame b) (hv : Monotone v) {a c : ℝ} (hac : a+2 ≤ c) (h₉ : c ≤ a+9)
    (hq : min (p.qq n v b a) (p.qq n v b c) ≤ 0.72) :
    (∫ s in a..c, hn.conn.theta v b s) ≤ -(999 * γ * n) :=
  hn.transport_bad_of_work hb hv hf.pos.le hf.width hac h₉ (fun t _ => hn.work_bound hf hb hv t) hq

end Par.Adm
end Bost.An.Cn

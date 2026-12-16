import Bost.An.Conn.Uniform
import Bost.An.Conn.Patterns

/-! # The connection estimates from the lag, differential and exterior power bounds -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix}
  {p : Par L f} {n e : ℕ} {γ ζ C : ℝ}

namespace Par.Adm

structure Bounds (hn : p.Adm n) (ζ C : ℝ) (e : ℕ) : Prop where
  beta_le : ∀ v b s i, Tame b → Monotone v → |hn.conn.beta v b s i| ≤ C * (n : ℝ) ^ (9 / 8 : ℝ)
  /-- crude bounds for the coefficients and their first derivatives -/
  a_le : ∀ v b s i, Tame b → Monotone v → |hn.conn.a v b s i| ≤ C * (n : ℝ) ^ e
  pd_M_le : ∀ v b s i j k, Tame b → Monotone v →
    |Conn.pd (fun v => hn.conn.M v b s i j) k v| ≤ C * (n : ℝ) ^ e
  pd_beta_le : ∀ v b s i k, Tame b → Monotone v →
    |Conn.pd (fun v => hn.conn.beta v b s i) k v| ≤ C * (n : ℝ) ^ e
  ds_M_le : ∀ v b s i j, Tame b → Monotone v →
    |deriv (fun s => hn.conn.M v b s i j) s| ≤ C * (n : ℝ) ^ e
  ds_beta_le : ∀ v b s i, Tame b → Monotone v →
    |deriv (fun s => hn.conn.beta v b s i) s| ≤ C * (n : ℝ) ^ e
  /-- Products of curvatures at different times -/
  curv : ∀ v b (s₀ : ℝ) (ss : List ℝ) (I : Finset ℤ), Tame b → Monotone v →
    (∀ s ∈ ss, s ∈ Set.Icc s₀ (s₀ + 9)) → I.card = 2 * ss.length →
    |((ss.map fun s => Gr.twoForm (hn.conn.M v b s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      (ζ * Lk n I.card) ^ I.card * Wt L n p.R v b I

def connEst (hn : p.Adm n) (hf : f.Good γ)
    (h : hn.Bounds ζ C e) : ConnEst L γ ζ p.R p.N C e n where
  toConn := hn.conn
  patterns := hn.patterns
  q := p.qq n
  Yc := p.Yq n
  Yc_nonneg := fun _ _ s y hb hv => p.cf.nonneg _ (hn.tP_prob hb hv s) y
  Yc_card := fun _ _ s hb hv => hn.Yq_card hb hv s
  Yc_prob := fun _ _ s hb hv => p.cf.prob _ (hn.tP_prob hb hv s)
  q_time := fun v b s c _ => by rw [qq, qq, tP_time]
  Yc_time := fun v b s c _ => by rw [Yq, Yq, tP_time]
  q_left := p.qq_left n
  Yc_left := fun v b s g y => by rw [Yq, Yq, tP_left, p.cf.equivar]
  q_shift := fun v b s m => by rw [qq, qq, tP_shift]
  Yc_shift := fun v b s m => by rw [Yq, Yq, tP_shift]
  q_cont := fun _ hb => hn.qq_cont hb
  Yc_cont := fun _ hb => hn.Yq_cont hb
  q_loc := fun _ _ _ _ _ _ _ hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc =>
    hn.q_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc
  transport := fun _ _ _ _ hb hv => hn.transport hf hb hv
  transport_bad := fun _ _ _ _ hb hv => hn.transport_bad hf hb hv
  transport_move := fun _ _ _ _ hb hv hac h₉ => hn.transport_move hf hb hv (by linarith) h₉
  beta_le := h.beta_le
  a_le := h.a_le
  pd_M_le := h.pd_M_le
  pd_beta_le := h.pd_beta_le
  ds_M_le := h.ds_M_le
  ds_beta_le := h.ds_beta_le
  curv := h.curv

end Par.Adm

theorem connExists_of_bounds (hf : f.Good γ)
    (h : ∀ ζ : ℝ, 0 < ζ → ∃ (p : Par L f) (C : ℝ) (e : ℕ),
      ∀ᶠ n : ℕ in atTop, ∀ hn : p.Adm n, hn.Bounds ζ C e) : ConnExists L := by
  refine ⟨γ,hf.pos,fun ζ hζ => ?_⟩
  obtain ⟨p,C,e,he⟩ := h ζ hζ
  refine ⟨p.R,p.N,C,e,by exact_mod_cast (show 1 ≤ p.R by have := p.R_ge; omega),?_⟩
  filter_upwards [p.adm_eventually,he] with n hn h
  exact ⟨hn.connEst hf (h hn)⟩

end Bost.An.Cn

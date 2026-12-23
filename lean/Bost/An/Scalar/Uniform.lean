module

public import Bost.An.Scalar.Scale

@[expose] public section

open Filter
open scoped unitInterval
noncomputable section
namespace Bost.An.Scalar
open Kernel Gr

theorem eventually_power (C s : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^s ≤ Real.exp (δ * n) := by
  have h := ((isLittleO_rpow_exp_pos_mul_atTop s hd).const_mul_left C).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  simp only [one_mul, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hn
  exact (le_abs_self _).trans hn

theorem eventually_sqrt (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (C * (n:ℝ)^(1/2:ℝ)) ≤ Real.exp (δ*n) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (C / δ)] with n hn
  change C / δ ≤ (n:ℝ)^(1/2:ℝ) at hn
  rw [Real.exp_le_exp]
  rw [div_le_iff₀ hd] at hn
  have he := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ))
  rw [mul_comm _ δ,mul_assoc,← Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num)] at he
  norm_num at he
  exact he

theorem eventually_scale {ζ : ℝ} (hz : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ζ * Lk n 1 := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (1 / ζ)] with n hn
  change 1 / ζ ≤ (n:ℝ)^(3/4:ℝ) at hn
  rw [div_le_iff₀ hz,mul_comm] at hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ hz.le
  unfold Lk
  rw [Nat.cast_one,Real.one_rpow,mul_one]
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num))

structure Size (ζ C : ℝ) (e n : ℕ) (δ : ℝ) : Prop where
  hn : 0 < (n:ℝ)
  scale : 1 ≤ ζ * Lk n 1
  short : ∀ k : ℕ, 1 ≤ k →
    (9 * (max 1 C * (n:ℝ)^(9/8:ℝ)) / Real.sqrt k)^k ≤
      Real.exp (δ*n) * (ζ * Lk n k)^k
  pulse : ∀ k : ℕ, 1 ≤ k →
    (max 1 C * (n:ℝ)^(9/8:ℝ) * Real.sqrt k)^k ≤ (ζ*Lk n (2*k))^(2*k)
  aux : 9 * C * (n:ℝ)^e ≤ Real.exp (δ*n)
  aux' : 18 * max 1 C * (n:ℝ)^(9/8:ℝ) ≤ Real.exp (δ*n)
  cut : ∀ s, 2 * |deriv Kernel.cut s| ≤ Real.exp (δ*n)

theorem size_eventually {ζ δ : ℝ} (hz : 0 < ζ) (hd : 0 < δ) (C : ℝ) (e : ℕ) :
    ∀ᶠ n in atTop, Size ζ C e n δ := by
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c,hc⟩ := small_factor (9 * max 1 C) ζ (by positivity) hz
  obtain ⟨U,_,hU⟩ := cut_bound
  filter_upwards [eventually_ge_atTop 1,eventually_scale hz,hc,eventually_sqrt c hd,
    small_factor' _ _ hC hz,eventually_power (9*C) e hd,
    eventually_power (18*max 1 C) (9/8) hd,eventually_power U 0 hd] with n hn h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨by exact_mod_cast hn,h₁,?_,h₄,by simpa using h₅,h₆,fun t => (hU t).trans
    (by simpa using h₇)⟩
  intro k hk
  rw [← mul_assoc 9]
  exact (h₂ k hk).trans (mul_le_mul_of_nonneg_right h₃
    (pow_nonneg (mul_nonneg hz.le (Lk_nonneg (by positivity) _)) _))

variable {H : Type*} [Group H] {L : WordLen H} {ζ δ γ ρ C : ℝ} {e n N : ℕ}

namespace Size

variable (u : Size ζ C e n δ) (hz : 0 < ζ) (hd : 0 < δ) (hr : 1 ≤ ρ)
  (A : ConnEst L γ ζ ρ N C e n) (τ : I) {v : ℤ → ℝ} {b : ℤ → H} (hb : Tame b)
  (hv : Monotone v) (s₀ : ℝ)

def frame : Frame H where
  C := A.toConn.scale τ
  b := b
  v := v
  tame := hb
  mono := hv
  degreeWeight k := ζ*Lk n k
  cutWeight := Wt L n ρ v b
  B := max 1 C * (n:ℝ)^(9/8:ℝ)
  P := Real.exp (δ*n)
  E := Real.exp (δ*n)
  start := s₀
  degree_nonneg k := mul_nonneg hz.le (Lk_nonneg u.hn.le k)
  degree_mono _ _ hk := mul_le_mul_of_nonneg_left (Lk_mono u.hn hk) hz.le
  degree_one := u.scale
  cut_one _ := wt_one L b hr
  cut_empty := by simp [Wt]
  cut_mul h := Wt_mul_le L (zero_le_one.trans hr) v b h
  hB := by positivity
  hP := Real.one_le_exp (by positivity)
  hE := Real.one_le_exp (by positivity)
  short := u.short
  pulse := u.pulse
  beta s i := by
    rw [Conn.scale_beta]
    exact (unit_mul_le τ).trans ((A.beta_le v b s i hb hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  curv ss J hs hJ := by
    refine (A.toConn.scale_prod_le τ v b ss J).trans ?_
    simpa only [foldr_eq_prod,wgt] using! A.curv v b s₀ ss J hb hv hs hJ

theorem auxiliary : (u.frame hz hd hr A τ hb hv s₀).Auxiliary := by
  have h₁ : C * (n:ℝ)^e ≤ Real.exp (δ*n) / 9 := by linarith [u.aux]
  constructor
  · intro k s i j
    change |Conn.pd (fun w => (A.toConn.scale τ).M w b s i j) k v| ≤ _
    simp only [Conn.scale_M,Conn.pd_const_mul]
    exact (unit_mul_le τ).trans ((A.pd_M_le v b s i j k hb hv).trans h₁)
  · intro k s i
    change |Conn.pd (fun w => (A.toConn.scale τ).beta w b s i) k v| ≤ _
    simp only [Conn.scale_beta,Conn.pd_const_mul]
    exact (unit_mul_le τ).trans ((A.pd_beta_le v b s i k hb hv).trans h₁)
  · intro s i
    change |(τ:ℝ) * A.a v b s i| ≤ Real.exp (δ*n) / 2
    exact (unit_mul_le τ).trans ((A.a_le v b s i hb hv).trans (by linarith [Real.exp_pos (δ*n)]))
  · change 9 * (max 1 C * (n:ℝ)^(9/8:ℝ)) ≤ Real.exp (δ*n) / 2
    linarith [u.aux']
  · exact u.cut

end Size

structure Estimates (A : Conn H) (L : WordLen H) (n ρ ζ D : ℝ) : Prop where
  le : ∀ (v : ℤ → ℝ) (b : ℤ → H), Tame b → Monotone v → ∀ (l : ℤ) (m : ℕ),
    len v l m ≤ 9 → ∀ J : Finset ℤ, let r := 256^(m+1) * D * Z L n ρ ζ v b J
      |K A b v m l J| ≤ r ∧ |W A b v m l J| ≤ r ∧
      |R A b v m l J| ≤ r ∧ |S A b v m l J| ≤ r

theorem estimates (u : Size ζ C e n δ) (hz : 0 < ζ) (hd : 0 < δ) (hr : 1 ≤ ρ)
    (A : ConnEst L γ ζ ρ N C e n) (τ : I) :
    Estimates (A.toConn.scale τ) L n ρ (64*ζ) (Real.exp (9*δ*n)) := by
  constructor
  intro v b hb hv l m hl J
  let F := u.frame hz hd hr A τ hb hv (v l)
  have hF : F.Auxiliary := u.auxiliary hz hd hr A τ hb hv _
  have hW : F.Within l m := ⟨le_rfl,by change v (l+(m:ℤ)) ≤ v l + 9; unfold len at hl; linarith⟩
  have hD : F.loss^3 = Real.exp (9*δ*n) := by
    change (Real.exp (δ*n) * Real.exp (δ*n) * Real.exp (δ*n))^3 = _
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hk := (Frame.jet_K hF hW).bound.mono (by norm_num : (16:ℝ) ≤ 64)
    (show 16^(m+1) * F.loss ≤ 256^(m+1) * F.loss^3 from mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (le_self_pow₀ F.loss_ge (by decide))
      F.loss_nn (by positivity))
  have hw := (Frame.jet_W hF hW).bound.mono (by norm_num : (16:ℝ) ≤ 64)
    (show 16^m * F.loss ≤ 256^(m+1) * F.loss^3 from mul_le_mul
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (16:ℝ) ≤ 256) m).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))) (le_self_pow₀ F.loss_ge (by decide))
      F.loss_nn (by positivity))
  rw [← hD]
  have hle : F.w 64 J = Z L n ρ (64*ζ) v b J := by simp [F,Frame.w,Size.frame,Z,mul_assoc]
  have h := And.intro (hk.le J) (And.intro (hw.le J)
    (And.intro ((Frame.bound_R hF hW).le J) ((Frame.bound_S hF hW).le J)))
  rw [hle] at h
  change |K F.C F.b F.v m l J| ≤ _ ∧ |W F.C F.b F.v m l J| ≤ _ ∧
    |R F.C F.b F.v m l J| ≤ _ ∧ |S F.C F.b F.v m l J| ≤ _
  exact h

theorem eventually_estimates (L : WordLen H) {ζ ε γ ρ C : ℝ} {N e : ℕ}
    (hz : 0 < ζ) (he : 0 < ε) (hr : 1 ≤ ρ) :
    ∀ᶠ n in atTop, ∀ A : ConnEst L γ (ζ/64) ρ N C e n, ∀ τ : I,
      Estimates (A.toConn.scale τ) L n ρ ζ (Real.exp (ε*n)) := by
  have h1 : 0 < ζ/64 := by positivity
  have h2 : 0 < ε/9 := by positivity
  filter_upwards [size_eventually h1 h2 C e] with n u A τ
  simpa only [show 64*(ζ/64) = ζ by ring,show 9*(ε/9)=ε by ring] using
    estimates u h1 h2 hr A τ

end Bost.An.Scalar

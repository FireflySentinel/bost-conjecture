module

public import Bost.LocallyCompact.FiniteCorrection
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.LocallyCompact

def haarCorrectionDegree (n : ℕ) : ℕ := ⌈Real.log (n:ℝ)⌉₊

theorem tendsto_haarCorrectionDegree : Tendsto haarCorrectionDegree atTop atTop := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun K => ?_
  filter_upwards [h.eventually_ge_atTop (K:ℝ)] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

theorem tendsto_haarCorrectionDegree_mul {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (2*(haarCorrectionDegree n : ℝ)+1)*(n:ℝ)^(-t)) atTop (𝓝 0) := by
  have hr := ((isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hf := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  have h := (hr.const_mul 2).add (hf.const_mul 3)
  simp only [mul_zero,add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : (haarCorrectionDegree n : ℝ) ≤ Real.log (n:ℝ)+1 := (Nat.ceil_lt_add_one (Real.log_nonneg hn₁)).le
  change _ ≤ 2*(Real.log (n:ℝ)/(n:ℝ)^t)+3*(n:ℝ)^(-t)
  rw [div_eq_mul_inv,← Real.rpow_neg (by positivity : 0 ≤ (n:ℝ))]
  calc
    _ ≤ (2*(Real.log (n:ℝ)+1)+1)*(n:ℝ)^(-t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

private theorem eventually_four_exp_decay {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 4*Real.exp (-c*n) ≤ Real.exp (-(c/2)*n) ∧ Real.exp (-(c/2)*n) ≤ 1/2 := by
  have hN : ∀ᶠ n : ℕ in atTop, 6/c ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hN] with n hn
  have hb : 3 ≤ (c/2)*n := by nlinarith [(div_le_iff₀ hc).mp hn]
  have hd : 4 ≤ Real.exp ((c/2)*n) := (by linarith : (4:ℝ) ≤ (c/2)*n+1).trans (Real.add_one_le_exp _)
  constructor
  · calc
      _ ≤ Real.exp ((c/2)*n)*Real.exp (-c*n) := mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · rw [show -(c/2)*(n:ℝ) = -((c/2)*n) by ring,Real.exp_neg]
    exact ((inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)).mpr (by linarith : 2 ≤ Real.exp ((c/2)*n))).trans_eq (by norm_num)

theorem eventually_haarFiniteCorrection_tail (D : ℕ → Type*) [∀ n, NormedRing (D n)] [∀ n, CompleteSpace (D n)]
    (a : (n : ℕ) → D n) (hOne : ∀ n, ‖(1:D n)‖ ≤ 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp (A*n))
    (hd : ∀ᶠ n : ℕ in atTop, ‖a n-a n*a n‖ ≤ Real.exp (-c*n))
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4*‖a n-a n*a n‖ ≤ 1/2 ∧
      ‖idemFix (a n)-finiteCorrection (a n) (b n)‖ ≤ Real.exp (-K*n) := by
  have hb' : ∀ᶠ n : ℕ in atTop, (A+1+K)/(c/2) ≤ (b n:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hb).eventually_ge_atTop _
  filter_upwards [ha,hd,eventually_four_exp_decay hc,hb',eventually_ge_atTop (5:ℕ)] with n hn hdn hc₀ hb₀ hlarge
  let x := a n
  let r := 4*‖x-x*x‖
  have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hre : r ≤ Real.exp (-(c/2)*n) := (mul_le_mul_of_nonneg_left hdn (by norm_num)).trans hc₀.1
  have hhalf := hre.trans hc₀.2
  refine ⟨hhalf,(norm_idemFix_sub_finiteCorrection (hhalf.trans_lt (by norm_num)) _).trans ?_⟩
  have hden : 0 < 1-r := by linarith
  have hpow : r^(b n+1) ≤ Real.exp (-(c/2)*(b n+1 : ℕ)*n) := by
    refine (pow_le_pow_left₀ hr hre _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hdiv : r^(b n+1)/(1-r) ≤ 2*Real.exp (-(c/2)*(b n+1 : ℕ)*n) := by
    apply (div_le_iff₀ hden).mpr
    refine hpow.trans ?_
    have hq : 1 ≤ 2*(1-r) := by linarith
    calc
      _ ≤ 2*(1-r)*Real.exp (-(c/2)*(b n+1 : ℕ)*n) := le_mul_of_one_le_left (Real.exp_nonneg _) hq
      _ = _ := by ring
  have hplus : 2*‖x‖+‖(1:D n)‖ ≤ 3*Real.exp (A*n) := by
    have hOneExp : 1 ≤ Real.exp (A*n) := Real.one_le_exp (mul_nonneg hA hn₀)
    linarith [hOne n]
  have h₆ : 6 ≤ Real.exp (n:ℝ) := ((by exact_mod_cast Nat.succ_le_succ hlarge : (6:ℝ) ≤ n+1)).trans (Real.add_one_le_exp _)
  have hk : A+1+K ≤ (c/2)*(b n+1 : ℕ) := by
    have hp := (div_le_iff₀ (by positivity : 0 < c/2)).mp hb₀
    push_cast
    linarith
  calc
    _ ≤ (3*Real.exp (A*n))*(2*Real.exp (-(c/2)*(b n+1 : ℕ)*n)) :=
      mul_le_mul hplus hdiv (by positivity) (by positivity)
    _ = 6*(Real.exp (A*n)*Real.exp (-(c/2)*(b n+1 : ℕ)*n)) := by ring
    _ ≤ Real.exp (n:ℝ)*(Real.exp (A*n)*Real.exp (-(c/2)*(b n+1 : ℕ)*n)) :=
      mul_le_mul_of_nonneg_right h₆ (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hk hn₀]

theorem eventually_haarFiniteCorrection_defect (D : ℕ → Type*) [∀ n, NormedRing (D n)] [∀ n, CompleteSpace (D n)]
    (a : (n : ℕ) → D n) (hOne : ∀ n, ‖(1:D n)‖ ≤ 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp (A*n))
    (hd : ∀ᶠ n : ℕ in atTop, ‖a n-a n*a n‖ ≤ Real.exp (-c*n))
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, let v := finiteCorrection (a n) (b n)
      ‖v‖ ≤ Real.exp ((A+1)*n) ∧ ‖v-v*v‖ ≤ Real.exp (-K*n) := by
  filter_upwards [ha, eventually_haarFiniteCorrection_tail D a hOne hA hc ha hd b hb (K+A+1),
    eventually_ge_atTop (9:ℕ)] with n hn htail hN
  dsimp only
  let x := a n
  let v := finiteCorrection x (b n)
  let r := 4*‖x-x*x‖
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hhalf : r ≤ 1/2 := htail.1
  have hsmall : r < 1 := hhalf.trans_lt (by norm_num)
  have hN₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hExp : 1 ≤ Real.exp (A*n) := Real.one_le_exp (mul_nonneg hA hN₀)
  have hfix : ‖idemFix x‖ ≤ 4*Real.exp (A*n) := by
    have hz : finiteCorrection x 0 = x := by simp [finiteCorrection]
    have h := norm_idemFix_sub_finiteCorrection hsmall 0
    rw [hz,pow_one] at h
    have hq : r/(1-r) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hsub : ‖idemFix x-x‖ ≤ 3*Real.exp (A*n) := by
      refine h.trans ((mul_le_of_le_one_right (by positivity) hq).trans ?_)
      linarith [hOne n]
    calc
      _ ≤ ‖idemFix x-x‖+‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (idemFix x-x) x
      _ ≤ _ := by linarith
  have hv : ‖v‖ ≤ 5*Real.exp (A*n) := by
    have ht : ‖v-idemFix x‖ ≤ 1 := by
      rw [norm_sub_rev]
      refine htail.2.trans (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hN₀
    calc
      _ ≤ ‖v-idemFix x‖+‖idemFix x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v-idemFix x) (idemFix x)
      _ ≤ _ := by linarith
  have hx10 : 10 ≤ Real.exp (n:ℝ) := ((by exact_mod_cast Nat.succ_le_succ hN : (10:ℝ) ≤ (n:ℝ)+1)).trans
    (Real.add_one_le_exp _)
  constructor
  · refine hv.trans ?_
    rw [add_mul,one_mul,Real.exp_add]
    exact (mul_comm 5 _).le.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _))
  · have h := norm_defect_le_near_idempotent (idemFix_mul_self hsmall : idemFix x*idemFix x = idemFix x) (a := v)
    refine h.trans ?_
    rw [norm_sub_rev]
    have hcoef : 1+‖v‖+‖idemFix x‖ ≤ 10*Real.exp (A*n) := by linarith
    calc
      _ ≤ (10*Real.exp (A*n))*Real.exp (-(K+A+1)*n) :=
        mul_le_mul hcoef htail.2 (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp (n:ℝ)*Real.exp (A*n))*Real.exp (-(K+A+1)*n) := by
        gcongr
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end Bost.LocallyCompact

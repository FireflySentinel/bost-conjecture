import Bost.An.Remainder.Size
import Bost.An.Rows.Budget

/-! # Matrix bounds after dividing by the weight of the starting row -/
noncomputable section
open scoped ENNReal
namespace Bost.An.Rows
open Kernel Ops

variable {H : Type} [Group H] {m : ℕ} {v : ℤ → ℝ} {b : ℤ → H}
  {t : Fin m → ℝ} {g : Fin (m+1) → H} {L : WordLen H} {n ρ ζ D a : ℝ} {C : Conn H}
  {I J : Finset ℤ}

def tailWeighted (p : TailTerm) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  entry (p.form C b v m 0) m I J * Z L n ρ ζ v b J / Z L n ρ ζ v b I

def tailCoeff (p : TailTerm) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  Real.exp (C.logZ b 0 m v) * tailWeighted p C L n ρ ζ v b m I J

theorem tailWeighted_le (p : TailTerm) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hdeg : AtMost (m+4) (p.form C b v m 0))
    (ha : ∀ U, |p.form C b v m 0 U| ≤ 256^(m+1) * D * Z L n ρ ζ v b U)
    (hm : 0 < m) (h : Track v b t g) (_ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m) :
    |tailWeighted p C L n ρ ζ v b m I J| ≤
      D * quad L g * factor H n ζ m * density n ρ t := by
  have hn := hr.trans hrn
  have hn' := zero_lt_one.trans_le hn
  rw [tailWeighted,abs_div,abs_mul,abs_of_pos (Z_pos L b hn' hr hz),
    abs_of_pos (Z_pos L b hn' hr hz)]
  have hw := (weighted_entry (H:=H)).choose_spec.2 L b n ρ ζ v m I J (p.form C b v m 0)
    (256^(m+1) * D) hn hr hz hm hI (mem_choices.mp hJ) hdeg
    (by positivity) ha
  rw [NN_eq h.times] at hw
  refine hw.trans ?_
  change 256^(m+1) * D * (geom H)^(m+1) * (ζ * Lk n m)^m *
    density n ρ t * lengthFactor L b m ≤ _
  have := geom_one H
  have := Lk_nonneg hn'.le m
  have := density_one (n:=n) hr t
  exact (mul_le_mul_of_nonneg_left (length_bound L h.labels) (by positivity)).trans_eq
    (by unfold factor base; rw [mul_pow]; ring)

theorem tailCoeff_le (p : TailTerm) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hdeg : AtMost (m+4) (p.form C b v m 0))
    (ha : ∀ U, |p.form C b v m 0 U| ≤ 256^(m+1) * D * Z L n ρ ζ v b U)
    (hm : 0 < m) (h : Track v b t g) (ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m)
    (A : H → ℝ≥0∞) (a s : ℝ) (hs : C.logZ b 0 m v - a * size L g ≤ s) :
    letters A g * ENNReal.ofReal |tailCoeff p C L n ρ ζ v b m I J| ≤
      ENNReal.ofReal (Real.exp s * D) * major L a A n ρ ζ g t := by
  have hw := tailWeighted_le p hr hrn hz hD hdeg ha hm h ht hI hJ
  have hf := factor_nonneg H (zero_le_one.trans (hr.trans hrn)) hz m
  have hq := zero_le_one.trans (quad_one L g)
  have hd := zero_le_one.trans (density_one (n:=n) hr t)
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hs)
  rw [Real.exp_add] at he
  have h' : |tailCoeff p C L n ρ ζ v b m I J| ≤
      Real.exp s * D * (Real.exp (a * size L g) * quad L g) *
        factor H n ζ m * density n ρ t := by
    rw [tailCoeff,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he hw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h')).trans_eq ?_
  rw [major,charge_eq,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end Bost.An.Rows

noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}
  {P : TailTerm} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}

def tailKernel (d : Scale L a M N ε) (τ : I) (P : TailTerm) (x : Chart H)
    (t : Fin x.m → ℝ) (g : Fin (m+1) → H) (J : Finset ℤ) (u : Fin m → ℝ) :=
  tailCoeff P (d.conn τ) L d.n d.ρ d.ζ (x.clock t u) (x.path g) m x.mark J

theorem tailKernel_le (d : Scale L a M N ε) (τ : I) (P : TailTerm)
    (ht : t ∈ simplex x.m) (hu : u ∈ simplex m) (B : H → ℝ≥0∞)
    (g : Fin (m+1) → H) {J : Finset ℤ} (hJ : J ∈ choices m) :
    letters B g * ‖d.tailKernel τ P x t g J u‖ₑ ≤
      ENNReal.ofReal (d.tailCost^(m+1)) * d.envelope B g u := by
  have h := x.track ht hu g
  by_cases hm : m = 0
  · have he : len (x.clock t u) 0 m < 2 := by simp [len,hm]
    simp only [tailKernel,tailCoeff,tailWeighted,entry,P.off (d.conn τ) _ h.mono (Or.inl he),
      zero_mul,Gr.zero_apply,mul_zero,zero_div,enorm_zero,zero_le]
  have hg := d.tail_bound P τ h.tame h.mono (h.duration hu)
  have hd := d.dpos
  have hh := pow_nonneg (zero_le_one.trans d.tailCost_one) (m+1)
  have hl : (d.conn τ).logZ (x.path g) 0 m (x.clock t u) - a * size L g ≤ d.γ*d.n/10 :=
    (sub_le_self _ (mul_nonneg d.ha.le (Nat.cast_nonneg _))).trans
      (log_le d.A d.hγ h.tame h.mono (h.duration hu) τ)
  have hD : 1 ≤ d.D := by
    exact le_trans (by norm_num : (1:ℝ) ≤ 8) ((le_max_left _ _).trans d.large)
  rw [tailKernel,← ofReal_norm,Real.norm_eq_abs]
  refine (tailCoeff_le P d.hr d.hrn d.hz (mul_nonneg hh hd.le) hg.degree ?_
    (Nat.pos_of_ne_zero hm) h hu x.old hJ B a _ hl).trans_eq ?_
  · intro U
    refine (hg.le U).trans (mul_le_mul_of_nonneg_right ?_
      (Z_pos L _ (zero_lt_one.trans_le d.hn) d.hr d.hz).le)
    exact (le_mul_of_one_le_right hh hD).trans (le_mul_of_one_le_left
      (mul_nonneg hh hd.le) (one_le_pow₀ (by norm_num)))
  change ENNReal.ofReal (d.D * (d.tailCost^(m+1) * d.D)) * _ = _
  rw [envelope,← mul_assoc (ENNReal.ofReal _),← ENNReal.ofReal_mul hh]
  rw [show d.D * (d.tailCost^(m+1) * d.D) = d.tailCost^(m+1) * (d.D*d.D) by ring]

end Bost.An.Rows.Scale

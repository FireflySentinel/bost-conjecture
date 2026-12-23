module

public import Bost.An.Ops.PartBound
public import Bost.An.Rows.Budget

@[expose] public section

noncomputable section
open scoped ENNReal
namespace Bost.An.Rows
open Kernel

variable {H : Type} [Group H] {m : ℕ} {v : ℤ → ℝ} {b : ℤ → H}
  {t : Fin m → ℝ} {g : Fin (m+1) → H}

variable {L : WordLen H} {n ρ ζ D a : ℝ} {C : Conn H}
  {I J : Finset ℤ}

def rowRatio (p : Gr ℝ) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  entry p m I J * Z L n ρ ζ v b J / Z L n ρ ζ v b I

def rowValue (p : Gr ℝ) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  Real.exp (C.logZ b 0 m v) * rowRatio p L n ρ ζ v b m I J

theorem rowRatio_le (p : Gr ℝ) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hd : AtMost (m+3) p) (ha : ∀ U, |p U| ≤ 256^(m+1) * D * Z L n ρ ζ v b U)
    (hm : 0 < m) (h : Track v b t g) (_ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m) :
    |rowRatio p L n ρ ζ v b m I J| ≤
      D * quad L g * factor H n ζ m * density n ρ t := by
  have hn := hr.trans hrn
  have hn' := zero_lt_one.trans_le hn
  rw [rowRatio,abs_div,abs_mul,abs_of_pos (Z_pos L b hn' hr hz),
    abs_of_pos (Z_pos L b hn' hr hz)]
  have hw := (weighted_entry (H:=H)).choose_spec.2 L b n ρ ζ v m I J p
    (256^(m+1) * D) hn hr hz hm hI (mem_choices.mp hJ) (hd.mono (by omega))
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

theorem rowValue_le (p : Gr ℝ) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hd : AtMost (m+3) p) (ha : ∀ U, |p U| ≤ 256^(m+1) * D * Z L n ρ ζ v b U)
    (hm : 0 < m) (h : Track v b t g) (ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m)
    (A : H → ℝ≥0∞) (a s : ℝ) (hs : C.logZ b 0 m v - a * size L g ≤ s) :
    letters A g * ENNReal.ofReal |rowValue p C L n ρ ζ v b m I J| ≤
      ENNReal.ofReal (Real.exp s * D) * major L a A n ρ ζ g t := by
  have hw := rowRatio_le p hr hrn hz hD hd ha hm h ht hI hJ
  have hf := factor_nonneg H (zero_le_one.trans (hr.trans hrn)) hz m
  have hq := zero_le_one.trans (quad_one L g)
  have hd := zero_le_one.trans (density_one (n:=n) hr t)
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hs)
  rw [Real.exp_add] at he
  have h' : |rowValue p C L n ρ ζ v b m I J| ≤
      Real.exp s * D * (Real.exp (a * size L g) * quad L g) *
        factor H n ζ m * density n ρ t := by
    rw [rowValue,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he hw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h')).trans_eq ?_
  rw [major,charge_eq,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  ac_rfl

namespace Scale
open Gr Scalar
variable {M ε : ℝ} {N : ℕ} (d : Rows.Scale L a M N ε)

theorem part_le (τ : unitInterval) (h : Track v b t g) (ht : t ∈ simplex m)
    {i : ℤ} (hi : i < 0) (J : Finset ℤ) :
    |part (d.conn τ) b v m i J| ≤ 256^(m+1) * d.D * Z L d.n d.ρ d.ζ v b J := by
  have hz := div_pos d.hz (show (0:ℝ) < 64 by norm_num)
  have hγ := d.hγ
  have hd : 0 < (d.γ/10)/9 := by positivity
  let F := d.size_est.frame hz hd d.hr d.A τ h.tame h.mono (v 0)
  have hF : F.Auxiliary := d.size_est.auxiliary hz hd d.hr d.A τ h.tame h.mono _
  have hW : F.Within 0 m := by
    have he := h.duration ht
    exact ⟨le_rfl,by change v (0+(m:ℤ)) ≤ v 0 + 9; unfold len at he; linarith⟩
  have hD : F.loss^3 = d.D := by
    let r := Real.exp (d.γ/10/9*d.n)
    change (r*r*r)^3 = Real.exp _
    unfold r
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← hD]
  have he := (Frame.bound_part hF hW hi).le J
  change _ ≤ _ * ((64 * (d.ζ/64 * Lk d.n J.card))^J.card * Wt L d.n d.ρ v b J) at he
  rw [← mul_assoc (64 : ℝ) (d.ζ/64)] at he
  rw [show 64*(d.ζ/64) = d.ζ by ring] at he
  exact he

theorem part_degree (hb : Tame b) (C : Conn H) (v : ℤ → ℝ) (m : ℕ) (i : ℤ) :
    AtMost (m+3) (part C b v m i) := by
  intro J hJ
  have he (w) := degree_R C hb w m 0 J (Or.inl (by omega))
  simp only [part,Gr.add_apply,Gr.smul_apply,gpd_apply,he,pd_const,smul_zero,add_zero]

theorem part_off (C : Conn H) (b : ℤ → H) (hv : Monotone v)
    {i : ℤ} (hi : i < 0) (h : len v 0 m < 2 ∨ 6 < len v 0 m) : part C b v m i = 0 := by
  have he (t : ℝ) : R C b (Function.update v i t) m 0 = 0 := by
    refine R_off C b (fun j k hj jk => ?_) ?_
    · rw [Function.update_of_ne (by omega : j ≠ i),Function.update_of_ne (by omega : k ≠ i)]
      exact hv jk
    simpa only [len,Function.update_of_ne (by omega : (0:ℤ)+m ≠ i),
      Function.update_of_ne hi.ne'] using h
  ext J
  simp [part,gpd_apply,pd,he,R_off C b (fun _ _ _ e => hv e) h]

theorem part_envelope (τ : unitInterval) (h : Track v b t g) (ht : t ∈ simplex m)
    (hI : ∀ j ∈ I, j < 0) (hJ : J ∈ choices m) {i : ℤ} (hi : i < 0)
    (B : H → ℝ≥0∞) :
    letters B g * ‖rowValue (part (d.conn τ) b v m i) (d.conn τ)
      L d.n d.ρ d.ζ v b m I J‖ₑ ≤ d.envelope B g t := by
  by_cases hm : 0 < m
  · rw [← ofReal_norm,Real.norm_eq_abs]
    exact rowValue_le _ d.hr d.hrn d.hz d.dpos.le (part_degree h.tame _ _ _ _)
      (d.part_le τ h ht hi) hm h ht hI hJ B a (d.γ*d.n/10)
      ((sub_le_self _ (mul_nonneg d.ha.le (Nat.cast_nonneg _))).trans
        (log_le d.A d.hγ h.tame h.mono (h.duration ht) τ))
  have hh : len v 0 m < 2 := by simp [len,show m = 0 by omega]
  simp [part_off _ _ h.mono hi (Or.inl hh),rowValue,rowRatio,entry]

end Scale
end Bost.An.Rows

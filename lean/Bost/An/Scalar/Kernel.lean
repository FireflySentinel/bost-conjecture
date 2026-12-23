module

public import Bost.An.Scalar.Jet

@[expose] public section

noncomputable section
namespace Bost.An.Scalar.Frame
open Gr Kernel
open scoped ContDiff
variable {H : Type*} [Group H] {F : Frame H} {m j : ℕ} {l : ℤ}

theorem card_exp (m : ℕ) : (m:ℝ)+1 ≤ 2^m := by
  exact_mod_cast Nat.lt_two_pow_self (n := m)

theorem r_cost (m : ℕ) (D : ℝ) :
    2 * (D * (16^m * D)) + ((Finset.range (m+1)).card : ℝ) * (4 * (16^m * D^2)) ≤
      64^(m+1) * D^2 := by
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ = (2 + (m+1:ℝ) * 4) * 16^m * D^2 := by ring
    _ ≤ 6 * 2^m * 16^m * D^2 := by gcongr; linarith [card_exp m, Nat.cast_nonneg (α := ℝ) m]
    _ = 6 * 32^m * D^2 := by rw [mul_assoc 6,← mul_pow]; norm_num
    _ ≤ _ := by rw [pow_succ' (64:ℝ)]; gcongr <;> norm_num

theorem jet_RW (hF : F.Auxiliary) (h : F.Within l m) (hj : j ≤ m) :
    F.Jet l (2*16) (4 * (16^m * F.loss^2)) (fun v =>
      (-1 : ℤ)^(m-j) • ((cut (len v l j) * cut (len v (l+j) (m-j)) - cut (len v l m)) •
        (W F.C F.b v j l * W F.C F.b v (m-j) (l+j)))) := by
  have ha := jet_W hF (l := l) (m := j) (h.sub le_rfl (by omega))
  have hb := (jet_W hF (l := l+j) (m := m-j) (h.sub (by omega) (by omega))).restrict
    (show l ≤ l+j by omega)
  have hc := (((cd_cut l j).mul (cd_cut (l+j) (m-j))).sub (cd_cut l m)).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hh : 2 * (2 * (16^j * F.loss * (16^(m-j) * F.loss))) =
      4 * (16^m * F.loss^2) := by
    calc
      _ = 4 * ((16^j * 16^(m-j)) * F.loss^2) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [← hh]
  refine ((ha.mul hb).smul hc ?_ (abs_cut₂ _ _ _)).sign _
  intro i hi t
  rw [len_fixed hi,len_fixed (show i < l+j by omega),len_fixed hi]

theorem jet_R (hF : F.Auxiliary) (h : F.Within l m) :
    F.Jet l 32 (64^(m+1)*F.loss^2) (fun v => Kernel.R F.C F.b v m l) := by
  have hd := (jet_dcut hF l m).mul (jet_W hF h)
  have hs := Jet.sum (I := Finset.range (m+1))
    (u := fun j v => (-1 : ℤ)^(m-j) •
      ((cut (len v l j) * cut (len v (l+j) (m-j)) - cut (len v l m)) •
        (W F.C F.b v j l * W F.C F.b v (m-j) (l+j))))
    (by norm_num : (1:ℝ) ≤ 2*16) (fun j hj => jet_RW hF h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hh := ((hd.sign m).add hs).neg.cost (r_cost _ _)
  rw [show (2:ℝ)*16 = 32 by norm_num] at hh
  exact hh

theorem old_bound {D c : ℝ} {f : (ℤ → ℝ) → Gr ℝ} (h : F.Jet l c D f) :
    F.Bound (2*c) D (oldD l f F.v) := by
  refine ⟨by linarith [h.bound.scale],h.bound.nn,fun I => ?_⟩
  let J := I.filter (· < l)
  have hj : (J.card:ℝ) ≤ 2^I.card := by
    have hcard : (J.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_filter_le I (· < l)
    linarith [card_exp I.card]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (i : ℤ) (hi : i ∈ J) :
      |(-1:ℤ)^(I.filter (· < i)).card • pd i (fun w => f w (I.erase i)) F.v| ≤ D * F.w c I := by
    refine ((h.pd i (Finset.mem_filter.mp hi).2).sign (I.filter (· < i)).card).le (I.erase i)
      |>.trans ?_
    exact mul_le_mul_of_nonneg_left (F.w_subset h.bound.scale (Finset.erase_subset _ _)) h.bound.nn
  apply (Finset.sum_le_sum hu).trans
  rw [Finset.sum_const,nsmul_eq_mul,F.w_two,mul_left_comm D]
  exact mul_le_mul_of_nonneg_right hj (mul_nonneg h.bound.nn (F.w_nonneg h.bound.scale _))

theorem conn_bound (hF : F.Auxiliary) (h : F.Within l m) :
    F.Bound 32 F.loss (connection F.C F.b F.v m l) := by
  refine (Bound.of_le F.Ppos.le ?_).mono (by norm_num) F.loss_P
  intro I
  by_cases hc : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    rw [connection,oneForm_singleton]
    split_ifs with hi
    · have he : l+(m:ℤ) ≠ i := by omega
      rw [F.C.pd_logZ F.tame,← add_sub_assoc,add_sub_cancel,Conn.endpoint,ite_eq_right he,add_zero]
      refine (abs_sub _ _).trans ((add_le_add (hF.a _ _) ?_).trans
        (show F.P / 2 + F.P / 2 ≤ F.P by linarith))
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := F.B)
        (fun s _ => by simpa using F.beta s i)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (F.mono (by omega))),mul_comm]
      exact (mul_le_mul_of_nonneg_right h.le F.hB).trans hF.beta
    · rw [abs_zero]; exact F.Ppos.le
  · rw [connection,oneForm_of_card_ne _ hc,abs_zero]; exact F.Ppos.le

theorem bound_WR (hF : F.Auxiliary) (h : F.Within l m) (hj : j ≤ m) :
    F.Bound (2*32) (64^(m+1) * F.loss^3)
      ((-1:ℤ)^(m-j) • (cut (len F.v l j) •
        (W F.C F.b F.v j l * Kernel.R F.C F.b F.v (m-j) (l+j)))) := by
  have ha := ((jet_W hF (l := l) (m := j) (h.sub le_rfl (by omega))).bound).raise
    (by norm_num : (16:ℝ) ≤ 32)
  have hb := (jet_R hF (l := l+j) (m := m-j) (h.sub (by omega) (by omega))).bound
  refine (((ha.mul hb).smul (abs_cut _)).sign _).cost ?_
  rw [one_mul]
  have hD := F.loss_nn
  calc
    _ = (16^j * 64^(m-j+1)) * F.loss^3 := by ring
    _ ≤ (64^j * 64^(m-j+1)) * F.loss^3 := by gcongr; norm_num
    _ = _ := by rw [← pow_add,show j+(m-j+1)=m+1 by omega]

theorem bound_S (hF : F.Auxiliary) (h : F.Within l m) :
    F.Bound 64 (256^(m+1) * F.loss^3) (Kernel.S F.C F.b F.v m l) := by
  have hr := jet_R hF h
  have hd := old_bound hr
  have hc := (conn_bound hF h).mul hr.bound
  have hs := Bound.sum (I := Finset.range (m+1))
    (d := fun _ => 64^(m+1) * F.loss^3)
    (a := fun j => (-1:ℤ)^(m-j) • (cut (len F.v l j) •
        (W F.C F.b F.v j l * Kernel.R F.C F.b F.v (m-j) (l+j))))
    (by norm_num : (1:ℝ) ≤ 2*32) (fun j hj => bound_WR hF h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hu := ((hd.add hc).sign m).add hs
  rw [show (2:ℝ)*32=64 by norm_num] at hu
  refine hu.cost ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hD := F.loss_nn
  have he : F.loss^2 ≤ F.loss^3 := pow_le_pow_right₀ F.loss_ge (by decide)
  calc
    _ ≤ 64^(m+1)*F.loss^3 + F.loss*(64^(m+1)*F.loss^2) +
        (m+1:ℝ) * (64^(m+1)*F.loss^3) := by gcongr
    _ = (2 + (m+1:ℝ)) * 64^(m+1) * F.loss^3 := by ring
    _ ≤ 4^(m+1) * 64^(m+1) * F.loss^3 := by
      have h₁ : (m:ℝ)+1 ≤ 4^m := (card_exp m).trans (by gcongr; norm_num)
      gcongr
      rw [pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    _ = _ := by rw [← mul_pow,show (4:ℝ)*64=256 by norm_num]

theorem bound_R (hF : F.Auxiliary) (h : F.Within l m) :
    F.Bound 64 (256^(m+1) * F.loss^3) (Kernel.R F.C F.b F.v m l) := by
  refine (jet_R hF h).bound.mono (by norm_num) ?_
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_right₀ F.loss_ge (by decide)) (sq_nonneg _) (by positivity)

end Bost.An.Scalar.Frame

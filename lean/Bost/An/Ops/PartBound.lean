import Bost.An.Ops.OldEntry
import Bost.An.Scalar.Uniform

/-! # Coefficient estimates for the partial derivatives of the transported kernel -/
noncomputable section
namespace Bost.An.Scalar.Frame
open Gr Kernel
variable {H : Type} [Group H] {F : Frame H} {m : ℕ} {i : ℤ}

theorem bound_log (hF : F.Auxiliary) (h : F.Within 0 m) (hi : i < 0) :
    |pd i (F.C.logZ F.b 0 m) F.v| ≤ 2*F.loss := by
  rw [F.C.pd_logZ F.tame,Conn.endpoint,Conn.endpoint,ite_eq_right (by omega : (m:ℤ) ≠ i),
    ite_eq_right hi.ne',add_zero,add_zero]
  have hu : |∫ s in F.v 0..F.v m, F.C.beta F.v F.b s i| ≤ F.P / 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := F.B)
      (fun s _ => by simpa using F.beta s i)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (F.mono (by omega))),mul_comm]
    have ht := h.le
    simp only [len,zero_add] at ht
    exact (mul_le_mul_of_nonneg_right ht F.hB).trans hF.beta
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hF.a _ _) (hF.a _ _))) hu).trans ?_)
  linarith [F.Ppos,F.loss_P]

theorem bound_part (hF : F.Auxiliary) (h : F.Within 0 m) (hi : i < 0) :
    F.Bound 64 (256^(m+1)*F.loss^3) (part F.C F.b F.v m i) := by
  have r := jet_R hF h
  refine ((r.pd i hi).add (r.bound.smul (bound_log hF h hi))).mono (by norm_num) ?_
  have h₁ : F.loss^2 ≤ F.loss^3 := pow_le_pow_right₀ F.loss_ge (by decide)
  have h₂ := F.loss_nn
  calc
    _ ≤ 64^(m+1)*F.loss^3 + 2*F.loss*(64^(m+1)*F.loss^2) := by gcongr
    _ = 3 * 64^(m+1)*F.loss^3 := by ring
    _ ≤ 4^(m+1) * 64^(m+1)*F.loss^3 := by
      gcongr
      exact le_trans (by norm_num : (3:ℝ) ≤ 4) (le_self_pow₀ (by norm_num) (by omega))
    _ = _ := by rw [← mul_pow,show (4:ℝ)*64=256 by norm_num]

end Bost.An.Scalar.Frame

import Bost.An.Rows.Family

/-! # Dependence of the kernel forms on scaling the connection -/
noncomputable section
open scoped ContDiff
namespace Bost.An
open Gr Kernel
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

namespace Conn

theorem scale_endpoint (τ : ℝ) (b : ℤ → H) (v : ℤ → ℝ) (l i : ℤ) :
    (C.scale τ).endpoint b v l i = τ * C.endpoint b v l i := by
  simp only [endpoint,scale_a,scale_theta,mul_add,mul_ite,mul_zero]

theorem scale_form (τ : ℝ) (b : ℤ → H) (l : ℤ) (v : ℤ → ℝ) :
    (C.scale τ).form b l v = τ • C.form b l v := by
  rw [form,form,← oneForm_smul]
  exact congrArg oneForm (funext (C.scale_endpoint τ b v l))

theorem scale_y (τ : ℝ) (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) :
    (C.scale τ).y b l r v = τ • C.y b l r v := by
  rw [y,y,← oneForm_smul]
  simp only [scale_beta,intervalIntegral.integral_const_mul,smul_eq_mul]

theorem scale_connection (τ : ℝ) (b : ℤ → H) (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    connection (C.scale τ) b v n l = τ • connection C b v n l := by
  rw [connection,connection,← oneForm_smul]
  have h : (C.scale τ).logZ b l (l+n) = fun v => τ * C.logZ b l (l+n) v :=
    funext (C.scale_logZ τ b l (l+n))
  have hd (i : ℤ) : Gr.pd i ((C.scale τ).logZ b l (l+n)) v =
      τ * Gr.pd i (C.logZ b l (l+n)) v := by rw [h]; exact pd_const_mul _ _ _ _
  simp only [hd,scale_endpoint,smul_eq_mul,mul_ite,mul_zero,mul_add]

end Conn
namespace Rows

theorem family_H (hb : Tame b) (l : ℤ) :
    FormFamily fun τ v => (C.scale τ).omega b l v - 1 := by
  have hf : FormFamily fun τ v => (C.scale τ).form b l v := by
    simp only [Conn.scale_form]
    exact FormFamily.scaled (C.gcd_form hb l)
  refine FormFamily.sub ?_ (FormFamily.const _)
  intro J
  unfold Conn.omega
  simp only [d_apply]
  exact Family.sum fun i _ => ((hf _).partialD i).zsmul _

theorem family_y (hb : Tame b) (l r : ℤ) :
    FormFamily fun τ v => (C.scale τ).y b l r v := by
  simp only [Conn.scale_y]
  exact FormFamily.scaled (cd_y C hb l r)

theorem family_K (hb : Tame b) (n : ℕ) (l : ℤ) :
    FormFamily fun τ v => K (C.scale τ) b v n l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => simp only [K]; exact family_H C hb _
    | 1 => simp only [K]; exact (family_y C hb _ _).mul (family_H C hb _)
    | n+2 =>
      simp only [K.eq_3]
      exact ((family_y C hb _ _).mul (ih (n+1) (by omega) _)).sub
        (FormFamily.sum fun i _ => (ih (min i n) (by omega) _).mul (ih (n-i) (by omega) _))

theorem family_W (hb : Tame b) (n : ℕ) (l : ℤ) :
    FormFamily fun τ v => W (C.scale τ) b v n l := by
  cases n with
  | zero => simp only [W]; exact FormFamily.const _
  | succ n => simp only [W]; exact FormFamily.zsmul _ (family_K C hb _ _)

theorem family_R (hb : Tame b) (n : ℕ) (l : ℤ) :
    FormFamily fun τ v => R (C.scale τ) b v n l := by
  unfold R
  exact FormFamily.neg ((FormFamily.zsmul _ ((FormFamily.fixed (cd_dcut l n)).mul
    (family_W C hb n l))).add
    (FormFamily.sum fun i _ => FormFamily.zsmul _
      (FormFamily.smul (((cd_cut l i).mul (cd_cut _ _)).sub (cd_cut l n))
        ((family_W C hb i l).mul (family_W C hb _ _)))))

theorem family_S (hb : Tame b) (n : ℕ) (l : ℤ) :
    FormFamily fun τ v => S (C.scale τ) b v n l := by
  have hc : FormFamily fun τ v => connection (C.scale τ) b v n l := by
    simp only [Conn.scale_connection]
    exact FormFamily.scaled (cd_connection C hb n l)
  unfold S
  exact (FormFamily.zsmul _ (((family_R C hb n l).diff l).add
    (hc.mul (family_R C hb n l)))).add
    (FormFamily.sum fun i _ => FormFamily.zsmul _ (FormFamily.smul (cd_cut l i)
      ((family_W C hb i l).mul (family_R C hb _ _))))

theorem Piece.family (p : Piece) (hb : Tame b) (m : ℕ) :
    FormFamily fun τ v => p.form (C.scale τ) b v m := by
  cases p with
  | k => exact family_K C hb _ _
  | w => exact family_W C hb _ _
  | r => exact family_R C hb _ _
  | s => exact family_S C hb _ _

end Rows
end Bost.An

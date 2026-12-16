import Bost.An.Ops.Columns

/-! # Smoothness in every finite history and future chart -/
noncomputable section
open scoped ContDiff
namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

theorem cd_H (hb : Tame b) (l : ℤ) : GCD ∞ (fun v => C.omega b l v - 1) :=
  ((C.gcd_form hb l).d (m := ∞) (by simp)).sub (GCD.const _)

theorem cd_y (hb : Tame b) (l r : ℤ) : GCD ∞ (C.y b l r) := by
  rw [show C.y b l r = _ from funext (C.y_eq hb l r)]
  exact ((C.gcd_form hb r).sub (C.gcd_form hb l)).sub
    ((GCD.scalar (C.cd_logZ hb l r)).d (by simp))

theorem cd_K (hb : Tame b) (n : ℕ) (l : ℤ) : GCD ∞ (fun v => K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => simp_rw [K]; exact cd_H C hb _
    | 1 => simp_rw [K]; exact (cd_y C hb _ _).mul (cd_H C hb _)
    | n+2 =>
      simp_rw [K.eq_3]
      exact ((cd_y C hb _ _).mul (ih (n+1) (by omega) _)).sub
        (GCD.sum fun i _ => (ih (min i n) (by omega) _).mul (ih (n-i) (by omega) _))

theorem cd_W (hb : Tame b) (n : ℕ) (l : ℤ) : GCD ∞ (fun v => W C b v n l) := by
  cases n with
  | zero => simp_rw [W]; exact GCD.const _
  | succ n => simp_rw [W]; exact GCD.zsmul _ (cd_K C hb _ _)

theorem cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cd_len (l : ℤ) (n : ℕ) : CD ∞ (fun v => len v l n) :=
  (CD.coord _).sub (CD.coord _)
theorem cd_cut (l : ℤ) (n : ℕ) : CD ∞ (fun v => cut (len v l n)) :=
  CD.comp cut_smooth (cd_len l n)
theorem cd_dcut (l : ℤ) (n : ℕ) : GCD ∞ (fun v => dcut v l n) :=
  GCD.smul (CD.comp (ContDiff.deriv' (n := ∞) (cut_smooth.of_le (by simp))) (cd_len l n)) (GCD.const _)

theorem cd_R (hb : Tame b) (n : ℕ) (l : ℤ) : GCD ∞ (fun v => R C b v n l) := by
  unfold R
  exact GCD.neg ((GCD.zsmul _ ((cd_dcut l n).mul (cd_W C hb n l))).add
    (GCD.sum fun i _ => GCD.zsmul _
      (GCD.smul (((cd_cut l i).mul (cd_cut _ _)).sub (cd_cut l n))
        ((cd_W C hb i l).mul (cd_W C hb _ _)))))

theorem cd_oldD {f : (ℤ → ℝ) → Gr ℝ} (hf : GCD ∞ f) (l : ℤ) : GCD ∞ (oldD l f) := by
  intro I
  exact CD.sum fun i _ => CD.zsmul _ ((hf _).pd (by simp) i)

theorem cd_connection (hb : Tame b) (n : ℕ) (l : ℤ) : GCD ∞ (fun v => connection C b v n l) := by
  unfold connection
  apply GCD.oneForm
  intro i
  by_cases hi : i < l
  · simp_rw [ite_eq_left hi]
    exact (C.cd_endpoint hb l i).add ((C.cd_logZ hb l _).pd (by simp) i)
  simp_rw [ite_eq_right hi]
  exact CD.const _

theorem cd_S (hb : Tame b) (n : ℕ) (l : ℤ) : GCD ∞ (fun v => S C b v n l) := by
  unfold S
  exact (GCD.zsmul _ ((cd_oldD (cd_R C hb n l) l).add
    ((cd_connection C hb n l).mul (cd_R C hb n l)))).add
    (GCD.sum fun i _ => GCD.zsmul _ (GCD.smul (cd_cut l i)
      ((cd_W C hb i l).mul (cd_R C hb _ _))))

theorem cd_entry {f : (ℤ → ℝ) → Gr ℝ} (hf : GCD ∞ f) (n : ℕ) (I J : Finset ℤ) :
    CD ∞ fun v => entry (f v) n I J :=
  (CD.const _).mul ((hf.mul (GCD.const (terminal n J))) _)

end Bost.An.Kernel

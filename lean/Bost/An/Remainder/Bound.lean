import Bost.An.Rows.Scale
import Bost.An.Pf.Expand

/-! # Weighted coefficient bounds for the exterior algebra -/
noncomputable section
namespace Bost.An.Rows.Scale
open Gr Kernel
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  {v : ℤ → ℝ} {b : ℤ → H} {d : Scale L a M N ε}

structure RowBound (d : Scale L a M N ε) (v : ℤ → ℝ) (b : ℤ → H)
    (k : ℕ) (B : ℝ) (f : Gr ℝ) : Prop where
  degree : AtMost k f
  nn : 0 ≤ B
  le : ∀ T, |f T| ≤ B * Z L d.n d.ρ d.ζ v b T

namespace RowBound
variable {k l m : ℕ} {B D : ℝ} {f g : Gr ℝ}

theorem mono (hf : d.RowBound v b k B f) (hl : k ≤ l) (hd : B ≤ D) :
    d.RowBound v b l D f :=
  ⟨hf.degree.mono hl,hf.nn.trans hd,fun T => (hf.le T).trans (mul_le_mul_of_nonneg_right hd
    (Z_pos L b (zero_lt_one.trans_le d.hn) d.hr d.hz).le)⟩

theorem mul (hf : d.RowBound v b k B f) (hg : d.RowBound v b l D g)
    (h : k+l ≤ m) : d.RowBound v b m (2^m * (B*D)) (f*g) := by
  have hb := hf.nn
  have hd := hg.nn
  have he := (hf.degree.mul hg.degree).mono h
  refine ⟨he,by positivity,fun T => ?_⟩
  have ht : 0 ≤ Z L d.n d.ρ d.ζ v b T :=
    (Z_pos L b (zero_lt_one.trans_le d.hn) d.hr d.hz).le
  rw [mul_assoc]
  by_cases hT : m < T.card
  · rw [he T hT,abs_zero]; positivity
  refine (abs_mul_le_wgt L (zero_lt_one.trans_le d.hn) (zero_le_one.trans d.hr)
    v b d.hz.le hb (I:=T) (f:=f) (g:=g) (G:=D) (fun J _ => hf.le J)
    (fun J _ => hg.le J)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hT))
    (mul_nonneg (mul_nonneg hb hd) ht)

theorem sub (hf : d.RowBound v b k B f) (hg : d.RowBound v b k D g) :
    d.RowBound v b k (B+D) (f-g) := by
  refine ⟨hf.degree.sub hg.degree,add_nonneg hf.nn hg.nn,fun T => ?_⟩
  rw [Gr.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.le T) (hg.le T))

theorem smul (hf : d.RowBound v b k B f) {c : ℝ} (hc : |c| ≤ D) :
    d.RowBound v b k (D*B) (c • f) := by
  have hd := (abs_nonneg _).trans hc
  refine ⟨AtMost.smul _ hf.degree,mul_nonneg hd hf.nn,fun T => ?_⟩
  rw [Gr.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul hc (hf.le T) (abs_nonneg _) hd

theorem sign (hf : d.RowBound v b k B f) (i : ℕ) :
    d.RowBound v b k B ((-1:ℤ)^i • f) := by
  refine ⟨AtMost.smul _ hf.degree,hf.nn,fun T => ?_⟩
  rw [Gr.smul_apply,zsmul_eq_mul,abs_mul]
  simpa only [Int.cast_pow,Int.cast_neg,Int.cast_one,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    using hf.le T

theorem sum {F : ℕ → Gr ℝ} (h : ∀ i ≤ m, d.RowBound v b k B (F i)) :
    d.RowBound v b k (((m:ℝ)+1)*B) (∑ i ∈ Finset.range (m+1), F i) := by
  have hb := (h 0 (Nat.zero_le _)).nn
  refine ⟨AtMost.sum (fun i hi => (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).degree),
    by positivity,fun T => ?_⟩
  rw [Gr.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i hi =>
    (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).le T)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc]
end RowBound

variable (d)
def cutoffCost : ℝ := Scalar.cut_bound.choose

def baseCost : ℝ := max (256*d.D) (max 1 (cutoffCost / (d.ζ * Lk d.n 1)))

theorem baseCost_one : 1 ≤ d.baseCost :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem bound_base {m : ℕ} : 256^(m+1) * d.D ≤ d.baseCost^(m+1) := by
  have hd : 1 ≤ d.D := le_trans (by norm_num : (1:ℝ) ≤ 8) ((le_max_left _ _).trans d.large)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by norm_num) d.dpos.le)
    (le_max_left _ _) (m+1))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by omega)) (by positivity)

theorem bound_dcut (v : ℤ → ℝ) (b : ℤ → H) (l : ℤ) (m : ℕ) :
    d.RowBound v b 1 d.baseCost (dcut v l m) := by
  have hd := zero_le_one.trans d.baseCost_one
  have hn := zero_lt_one.trans_le d.hn
  have hz := d.hz
  refine ⟨AtMost.of_deg (degree_dcut v l m),hd,fun T => ?_⟩
  have ht : 0 < Z L d.n d.ρ d.ζ v b T := Z_pos L b hn d.hr d.hz
  by_cases h : T.card = 1
  · have hu : cutoffCost ≤ d.baseCost * (d.ζ * Lk d.n 1) := by
      apply (div_le_iff₀ (by unfold Lk; positivity)).mp
      exact (le_max_right _ _).trans (le_max_right _ _)
    rw [Z,h,pow_one,← mul_assoc]
    refine le_trans ?_ (hu.trans (le_mul_of_one_le_right (by unfold Lk; positivity) (wt_one L b d.hr)))
    unfold dcut
    rw [Gr.smul_apply,smul_eq_mul,abs_mul,Gr.sub_apply]
    have h1 (j : ℤ) : |(dv j : Gr ℝ) T| ≤ 1 := by
      rw [dv_apply]; split_ifs <;> norm_num
    refine le_trans ?_ (Scalar.cut_bound.choose_spec.2 (len v l m))
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [h1 (l+m),h1 l])) (abs_nonneg _)
  have he (i : ℤ) : T ≠ {i} := fun e => h (by rw [e]; simp)
  simp only [dcut,Gr.smul_apply,Gr.sub_apply,dv_apply,ite_eq_right (he _),sub_zero,smul_zero,
    abs_zero]
  exact mul_nonneg hd ht.le

end Bost.An.Rows.Scale

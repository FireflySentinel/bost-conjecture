import Bost.An.Conn.Primitive

/-! # Reading the ordered jump kernel on an increasing sequence of cuts -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {d x y : ℝ} {v : ℤ → ℝ}

def jumpLag (d x w : ℝ) := psi w * U d (w-x)
def before (j m : ℤ) : ℝ := if m ≤ j then 1 else 0
def midpoint (i m : ℤ) := (before (i-1) m + before i m) / 2

theorem jumpLag_int (hd : 0 < d) (x : ℝ) : Integrable (jumpLag d x) :=
  (psi_cont.integrable_of_hasCompactSupport psi_supp).mul_bdd (c := 1)
    ((U_meas d).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact U_abs hd _)

theorem Hs_left (d : ℝ) (h : y ≤ x) :
    Hs d (-1) x y = ∫ w in Iic y, jumpLag d x w := by
  rw [Hs,neg_add_cancel,zero_div,zero_mul,sub_zero,
    integral_Iic_eq_integral_Iio,integral_Iic_eq_integral_Iio]
  refine setIntegral_congr_fun measurableSet_Iio fun w hw => ?_
  rw [jumpLag,U_neg d (sub_neg.mpr (lt_of_lt_of_le hw h))]

theorem Hs_right (d : ℝ) (h : x ≤ y) :
    Hs d 1 x y = -(∫ w in Ioi y, jumpLag d x w) := by
  have hi : Integrable (fun w => psi w * Us d 1 (w-x)) :=
    (psi_cont.mul ((Us_cont d 1).comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      psi_supp.mul_right
  rw [Hs,show (1+1:ℝ)/2 = 1 by norm_num,one_mul,← integral_add_compl measurableSet_Iic hi (s := Iic y),
    compl_Iic,sub_add_cancel_left]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  rw [jumpLag,U_pos d (sub_pos.mpr (lt_of_le_of_lt h hw))]

theorem Hs_mid (hd : 0 < d) (hv : Monotone v) (s : ℝ) (i m : ℤ) :
    Hs d ((m-i).sign : ℝ) (v i-s) (v m-s) =
      midpoint i m * (∫ w, jumpLag d (v i-s) w) - ∫ w in Ioi (v m-s), jumpLag d (v i-s) w := by
  have hi := integral_add_compl measurableSet_Iic (jumpLag_int hd (v i-s)) (s := Iic (v m-s))
  rw [compl_Iic] at hi
  rcases lt_trichotomy m i with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg (sub_neg.mpr h),Int.cast_neg,Int.cast_one,Hs_left d
      (sub_le_sub_right (hv h.le) _)]
    simp only [midpoint,before,ite_eq_left (show m ≤ i-1 by omega),ite_eq_left h.le]
    linarith
  · subst m
    rw [sub_self,Int.sign_zero,Int.cast_zero]
    have he := Hs_average d (v i-s) (v i-s)
    rw [Hs_left d le_rfl,Hs_right d le_rfl] at he
    simp [midpoint,before]
    linarith
  · rw [Int.sign_eq_one_of_pos (sub_pos.mpr h),Int.cast_one,Hs_right d
      (sub_le_sub_right (hv h.le) _)]
    simp [midpoint,before,show ¬m ≤ i-1 by omega,not_le.mpr h]

theorem jumpLag_heav (d x y : ℝ) :
    (∫ w, jumpLag d x w * heav (w-y)) = ∫ w in Ioi y, jumpLag d x w := by
  rw [← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Eventually.of_forall fun w => by
    by_cases h : y < w <;> simp [heav,sub_pos,h,indicator])

end Bost.An.Cn

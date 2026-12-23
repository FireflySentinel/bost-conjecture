module

public import Bost.Almost.DiracHodgeWeight
public import Bost.Analytic.CompactStrongDual

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P)

def graphWeightInterp (t : I) : E →L[ℂ] E := (1-t.val) • P+t.val • 1

def graphWeightRatioFun (t : I) (r : ℝ) : ℝ := if t.val=0 then 1 else ((1-t.val)*r)/((1-t.val)*r+t.val)

def graphWeightRatio (t : I) : E →L[ℂ] E := cfc (graphWeightRatioFun t) P

include hP in
theorem graphWeightInterp_cfc (t : I) : graphWeightInterp P t = cfc (fun r : ℝ => (1-t.val)*r+t.val) P := by
  have h := IsSelfAdjoint.of_nonneg hP
  calc
    _ = cfc ((1-t.val) * ·) P + cfc (fun _ : ℝ => t.val) P := by
      rw [cfc_const_mul_id _ P h,cfc_const _ P h,Algebra.algebraMap_eq_smul_one]
      rfl
    _ = _ := (cfc_add (a := P) ((1-t.val) * ·) (fun _ : ℝ => t.val)
      (continuous_const.mul continuous_id).continuousOn continuousOn_const).symm

theorem graphWeightRatioFun_nonneg (t : I) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ graphWeightRatioFun t r := by
  unfold graphWeightRatioFun
  split
  · exact zero_le_one
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hr)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hr) t.property.1)

theorem graphWeightRatioFun_le_one (t : I) {r : ℝ} (hr : 0 ≤ r) : graphWeightRatioFun t r ≤ 1 := by
  unfold graphWeightRatioFun
  split
  · exact le_rfl
  · have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm (by assumption))
    rw [div_le_one (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hr) ht)]
    linarith

include hP in
theorem graphWeightRatioFun_continuousOn (t : I) : ContinuousOn (graphWeightRatioFun t) (spectrum ℝ P) := by
  by_cases ht : t.val=0
  · rw [show graphWeightRatioFun t = fun _ => 1 from funext (fun _ => ite_eq_left ht)]
    exact continuousOn_const
  · have hh : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    rw [show graphWeightRatioFun t = fun r => ((1-t.val)*r)/((1-t.val)*r+t.val) from funext (fun _ => ite_eq_right ht)]
    exact (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      (fun r hr => ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
        (spectrum_nonneg_of_nonneg hP hr)) hh))

include hP in
theorem graphWeightRatio_norm (t : I) : ‖graphWeightRatio P t‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro r hr
  have h := spectrum_nonneg_of_nonneg hP hr
  rw [Real.norm_eq_abs,abs_of_nonneg (graphWeightRatioFun_nonneg t h)]
  exact graphWeightRatioFun_le_one t h

include hP in
theorem graphWeightRatio_zero : graphWeightRatio P 0=1 := by
  rw [graphWeightRatio,show graphWeightRatioFun 0 = fun _ => 1 from funext (fun _ => ite_eq_left rfl),cfc_const_one ℝ P (ha := IsSelfAdjoint.of_nonneg hP)]

theorem graphWeightRatio_one : graphWeightRatio P 1=0 := by
  rw [graphWeightRatio,show graphWeightRatioFun 1 = fun _ => 0 from funext (fun _ => by norm_num [graphWeightRatioFun]),cfc_const_zero ℝ P]

include hP in
theorem graphWeightRatio_mul_interp (t : I) : graphWeightRatio P t*graphWeightInterp P t=(1-t.val) • P := by
  have ht := graphWeightRatioFun_continuousOn P hP t
  calc
    _ = cfc (fun r : ℝ => graphWeightRatioFun t r*((1-t.val)*r+t.val)) P := by
      rw [graphWeightInterp_cfc P hP t,graphWeightRatio]
      exact (cfc_mul _ _ _ ht ((continuous_const.mul continuous_id).add continuous_const).continuousOn).symm
    _ = cfc ((1-t.val) * ·) P := by
      apply cfc_congr
      intro r hr
      by_cases hz : t.val=0
      · simp [graphWeightRatioFun,hz]
      · have hh : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm hz)
        have hn : (1-t.val)*r+t.val ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr t.property.2) (spectrum_nonneg_of_nonneg hP hr)) hh)
        change graphWeightRatioFun t r*((1-t.val)*r+t.val)=(1-t.val)*r
        rw [graphWeightRatioFun,ite_eq_right hz,div_mul_cancel₀ _ hn]
    _ = _ := cfc_const_mul_id _ P (IsSelfAdjoint.of_nonneg hP)

include hP in
theorem graphWeightRatio_commute_interp (t : I) : Commute (graphWeightRatio P t) (graphWeightInterp P t) := by
  rw [graphWeightInterp_cfc P hP t]
  exact ((Commute.refl P).cfc_real _).symm.cfc_real _ |>.symm

include hP in
theorem graphWeightRatio_sub_one_mul (t : I) (ht : t.val<1) :
    (graphWeightRatio P t-1)*P = -(t.val/(1-t.val)) • graphWeightRatio P t := by
  let B := graphWeightRatio P t
  have h := graphWeightRatio_mul_interp P hP t
  change B*((1-t.val) • P+t.val • 1)=(1-t.val) • P at h
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one] at h
  have he : (1-t.val) • (B*P-P)=-(t.val • B) := by
    rw [smul_sub]
    calc _ = (1-t.val) • (B*P) - ((1-t.val) • (B*P)+t.val • B) := by rw [h]
         _ = _ := by abel
  have h' := congrArg (fun X : E →L[ℂ] E => (1-t.val)⁻¹ • X) he
  rw [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ht.ne'),one_smul,smul_neg,smul_smul] at h'
  rw [sub_mul,one_mul,neg_smul]
  rw [div_eq_mul_inv,mul_comm t.val]
  exact h'

end Bost.Lafforgue.Dirac

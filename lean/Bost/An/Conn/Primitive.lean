import Bost.An.Conn.Covariance

/-! # Integrating the lag kernel against a step function -/
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ}

def prim (d σ w u : ℝ) := psi u * Us d σ (w-u)
def density (d w u : ℝ) := deriv psi u * U d (w-u) + 2 * (rhoD d (u,w) * psi u)

theorem prim_smooth (d σ w : ℝ) : ContDiff ℝ 1 (prim d σ w) :=
  psi_smooth.mul ((Us_smooth d σ).comp (contDiff_const.sub contDiff_id))

theorem prim_supp (d σ w : ℝ) : HasCompactSupport (prim d σ w) := psi_supp.mul_right

theorem prim_deriv (d σ w u : ℝ) : deriv (prim d σ w) u =
    deriv psi u * Us d σ (w-u) + 2 * (rhoD d (u,w) * psi u) := by
  have h := ((psi_diff u).hasDerivAt.mul
    ((Us_hasDerivAt d σ _).comp u ((hasDerivAt_id' u).const_sub w))).deriv
  change deriv (prim d σ w) u = _ at h
  rw [h]
  unfold rhoD
  simp only [Function.comp_apply]
  ring

theorem density_ae (d w : ℝ) : density d w =ᵐ[volume]
    fun u => deriv (prim d 1 w) u - 2 * (Ioi w).indicator (deriv psi) u := by
  have h : ∀ᵐ u : ℝ, u ≠ w := by simp [ae_iff]
  filter_upwards [h] with u hu
  rw [density,prim_deriv]
  rcases lt_or_gt_of_ne hu with hl|hr
  · rw [indicator_of_notMem (show u ∉ Ioi w from not_lt.mpr hl.le), U_pos d (sub_pos.mpr hl)]
    ring
  · rw [indicator_of_mem (show u ∈ Ioi w from hr), U_neg d (sub_neg.mpr hr)]
    unfold Us
    ring

theorem prim_int (d σ w : ℝ) : Integrable (deriv (prim d σ w)) :=
  ((prim_smooth d σ w).continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (prim_supp d σ w).deriv

theorem step_int (w : ℝ) : Integrable (fun u => 2 * (Ioi w).indicator (deriv psi) u) :=
  ((deriv_psi_cont.integrable_of_hasCompactSupport deriv_psi_supp).indicator measurableSet_Ioi).const_mul _

theorem density_int (d w : ℝ) : Integrable (density d w) :=
  ((prim_int d 1 w).sub (step_int w)).congr (density_ae d w).symm

theorem density_total (d w : ℝ) : (∫ u, density d w u) = 2 * psi w := by
  rw [integral_congr_ae (density_ae d w),integral_sub (prim_int d 1 w) (step_int w),
    integral_const_mul,integral_indicator measurableSet_Ioi, psi_supp.integral_Ioi_deriv_eq psi_smooth,
    ← integral_add_compl measurableSet_Iic (prim_int d 1 w) (s := Iic w),compl_Iic,
    (prim_supp d 1 w).integral_Iic_deriv_eq (prim_smooth d 1 w),
    (prim_supp d 1 w).integral_Ioi_deriv_eq (prim_smooth d 1 w)]
  ring

theorem density_tail (d : ℝ) {w x : ℝ} (hx : w ≠ x) : (∫ u in Ioi x, density d w u) =
    2 * psi w * heav (w-x) - psi x * U d (w-x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · have he : (∫ u in Ioi x, density d w u) = ∫ u in Ioi x, deriv (prim d (-1) w) u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [density,prim_deriv,U_neg d (sub_neg.mpr (h.trans hu))]
    rw [he,(prim_supp d (-1) w).integral_Ioi_deriv_eq (prim_smooth d (-1) w),
      prim,heav,ite_eq_right (not_lt.mpr (sub_nonpos.mpr h.le)),U_neg d (sub_neg.mpr h)]
    ring
  · rw [integral_congr_ae (ae_restrict_of_ae (density_ae d w)),
      integral_sub (prim_int d 1 w).integrableOn (step_int w).integrableOn,
      integral_const_mul,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right h.le,
      (prim_supp d 1 w).integral_Ioi_deriv_eq (prim_smooth d 1 w),
      psi_supp.integral_Ioi_deriv_eq psi_smooth,prim,heav,ite_eq_left (sub_pos.mpr h),
      U_pos d (sub_pos.mpr h)]
    ring

theorem density_ibp (d w : ℝ) (T : Finset ℤ) (x c : ℤ → ℝ) (a : ℝ)
    (hx : ∀ i ∈ T, w ≠ x i) :
    (∫ u, density d w u * (a - ∑ i ∈ T, heav (u-x i) * c i)) =
      2 * psi w * (a - ∑ i ∈ T, heav (w-x i) * c i)
      + ∑ i ∈ T, psi (x i) * U d (w-x i) * c i := by
  have he (i : ℤ) (u : ℝ) : density d w u * (heav (u-x i) * c i) =
      (Ioi (x i)).indicator (density d w) u * c i := by
    by_cases hu : x i < u <;> simp [heav,sub_pos,indicator,hu]
  have hi (i : ℤ) : Integrable fun u => (Ioi (x i)).indicator (density d w) u * c i :=
    ((density_int d w).indicator measurableSet_Ioi).mul_const _
  simp_rw [mul_sub, Finset.mul_sum, he]
  rw [integral_sub ((density_int d w).mul_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_mul_const,density_total,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_mul_const, integral_indicator measurableSet_Ioi]
  rw [sub_add_eq_add_sub,add_sub_assoc,← Finset.sum_sub_distrib]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [density_tail d (hx i hi)]
  ring

end Bost.An.Cn

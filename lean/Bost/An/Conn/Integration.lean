import Bost.An.Conn.Centre
import OAI.Analysis.Conductivity.Variational.CompactParametricIntegral

/-! # Smooth parameter dependence for the signed lag kernel -/
open scoped ContDiff
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Bost.An.Cn

def box : Set (ℝ × ℝ) := Icc (-(3/4)) (-(1/4)) ×ˢ Icc (-(3/4)) (-(1/4))
theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

def kernel (d : ℝ) (p : ℝ × ℝ) : ℝ := psi p.1 * psi p.2 * U d (p.2-p.1)

theorem psibox_zero (p : ℝ × ℝ) (hp : p ∉ box) : psi p.1 * psi p.2 = 0 := by
  by_contra h
  exact hp ⟨Ioo_subset_Icc_self (Classical.byContradiction fun h' => h (by rw [psi_zero h', zero_mul])),
    Ioo_subset_Icc_self (Classical.byContradiction fun h' => h (by rw [psi_zero h', mul_zero]))⟩

theorem kernel_zero (d : ℝ) (p : ℝ × ℝ) (hp : p ∉ box) : kernel d p = 0 := by
  rw [kernel, psibox_zero p hp, zero_mul]

theorem kernel_meas (d : ℝ) : Measurable (kernel d) :=
  ((psi_cont.measurable.comp measurable_fst).mul (psi_cont.measurable.comp measurable_snd)).mul
    ((U_meas d).comp (measurable_snd.sub measurable_fst))

theorem kernel_bound (d : ℝ) (p : ℝ × ℝ) : ‖kernel d p‖ ≤ 2 := by
  have hs : |Real.sign (p.2 - p.1)| ≤ 1 := by
    rcases Real.sign_apply_eq (p.2-p.1) with h|h|h <;> rw [h] <;> norm_num
  simp only [kernel, Real.norm_eq_abs, abs_mul]
  simpa [U] using mul_le_mul (mul_le_mul (abs_psi_le p.1) (abs_psi_le p.2) (abs_nonneg _) zero_le_one)
    (Us_abs d hs (p.2-p.1)) (abs_nonneg _) (by norm_num)

theorem kernel_integrable (d : ℝ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun p => kernel d p * G p) := by
  have h : IntegrableOn (fun p => kernel d p * G p) box := by
    refine ((hG.norm.continuousOn.integrableOn_compact box_compact).const_mul (2 : ℝ)).mono'
      ((kernel_meas d).mul hG.measurable).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (kernel_bound d p) (norm_nonneg _)
  exact (integrableOn_iff_integrable_of_support_subset fun p hp =>
    Classical.byContradiction fun h' => hp (by rw [kernel_zero d p h', zero_mul])).mp h

theorem kernel_smooth_integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (d : ℝ) {G : X × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => ∫ p, kernel d p * G (x,p)) := by
  let A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have ha : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hb : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  let F := fun z : X × (ℝ × ℝ) => psi z.2.1 * psi z.2.2 * G z
  let R := fun z : X × (ℝ × ℝ) => lag ((z.2.2-z.2.1)/d) * F z
  have hF : ContDiff ℝ ∞ F :=
    ((psi_smooth.comp (contDiff_fst.comp contDiff_snd)).mul
      (psi_smooth.comp (contDiff_snd.comp contDiff_snd))).mul hG
  have hR : ContDiff ℝ ∞ R :=
    (lag_smooth.comp (((contDiff_snd.comp contDiff_snd).sub
      (contDiff_fst.comp contDiff_snd)).div_const d)).mul hF
  have he (x : X) : (∫ p, kernel d p * G (x,p)) =
      ((∫ p in box, F (x,p) ∂volume.restrict A) - ∫ p in box, F (x,p) ∂volume.restrict B) -
        ∫ p in box, R (x,p) := by
    let f := fun p => F (x,p)
    let r := fun p => R (x,p)
    have hf : Continuous f := hF.continuous.comp (continuous_const.prodMk continuous_id)
    have hr : Continuous r := hR.continuous.comp (continuous_const.prodMk continuous_id)
    have hf0 (p : ℝ × ℝ) (hp : p ∉ box) : f p = 0 := by simp only [f, F, psibox_zero p hp, zero_mul]
    have hr0 (p : ℝ × ℝ) (hp : p ∉ box) : r p = 0 := by
      simp only [r, R, F, psibox_zero p hp, zero_mul, mul_zero]
    have hfi : Integrable f := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact box_compact fun p hp => Classical.byContradiction fun h => hp (hf0 p h))
    have hri : Integrable r := hr.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact box_compact fun p hp => Classical.byContradiction fun h => hp (hr0 p h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
      setIntegral_eq_integral_of_forall_compl_eq_zero hf0, setIntegral_eq_integral_of_forall_compl_eq_zero hr0,
      ← integral_indicator ha, ← integral_indicator hb,
      ← integral_sub (hfi.indicator ha) (hfi.indicator hb)]
    refine Eq.trans ?_ (integral_sub ((hfi.indicator ha).sub (hfi.indicator hb)) hri)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ = A.indicator f p - B.indicator f p - r p
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · rw [indicator_of_mem (show p ∈ A from h), indicator_of_notMem (show p ∉ B from h.not_gt)]
      simp only [kernel, U, Us, Real.sign_of_pos (sub_pos.mpr h), r, R, f, F]
      ring
    · rw [indicator_of_notMem (show p ∉ A from not_lt.mpr h.ge),
        indicator_of_notMem (show p ∉ B from not_lt.mpr h.le)]
      simp [kernel, U, Us, h, r, R, lag_zero]
    · rw [indicator_of_notMem (show p ∉ A from h.not_gt), indicator_of_mem (show p ∈ B from h)]
      simp only [kernel, U, Us, Real.sign_of_neg (sub_neg.mpr h), r, R, f, F]
      ring
  simp_rw [he]
  exact ((OAI.ScalarConductivity.contDiff_compact_integral hF box_compact).sub
    (OAI.ScalarConductivity.contDiff_compact_integral hF box_compact)).sub
    (OAI.ScalarConductivity.contDiff_compact_integral hR box_compact)

end Bost.An.Cn

namespace Bost.An.Cn

theorem kernel_deriv_integral (d : ℝ) {G D : ℝ × (ℝ × ℝ) → ℝ} (hG : Continuous G)
    (hD : Continuous D) (h : ∀ (x : ℝ) p, HasDerivAt (fun t => G (t,p)) (D (x,p)) x) (x : ℝ) :
    HasDerivAt (fun t => ∫ p, kernel d p * G (t,p)) (∫ p, kernel d p * D (x,p)) x := by
  have hg (t : ℝ) : Continuous (fun p => G (t,p)) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hd (t : ℝ) : Continuous (fun p => D (t,p)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod box_compact).exists_bound_of_continuousOn
    hD.continuousOn
  have hbound : Integrable (box.indicator (fun _ => 2 * C)) :=
    (integrable_indicator_iff box_compact.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact box_compact)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t p => kernel d p * G (t,p)) (F' := fun t p => kernel d p * D (t,p))
    (closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (kernel_integrable d (hg t)).aestronglyMeasurable)
    (kernel_integrable d (hg x)) (kernel_integrable d (hd x)).aestronglyMeasurable
    ?_ hbound (Eventually.of_forall fun p t _ => (h t p).const_mul _)).2
  refine Eventually.of_forall fun p t ht => ?_
  by_cases hp : p ∈ box
  · rw [indicator_of_mem hp, norm_mul]
    exact mul_le_mul (kernel_bound d p) (hC (t,p) ⟨ht, hp⟩) (norm_nonneg _) (by norm_num)
  · simp [indicator_of_notMem hp, kernel_zero d p hp]

end Bost.An.Cn

namespace Bost.An.Cn

theorem kernel_pd {G : (ℤ → ℝ) → (ℝ × ℝ) → ℝ} (d : ℝ) (v : ℤ → ℝ) (i : ℤ)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => G (Function.update v i z.1) z.2)) :
    Gr.pd i (fun w => ∫ p, kernel d p * G w p) v = ∫ p, kernel d p * Gr.pd i (fun w => G w p) v ∧
    Integrable (fun p => kernel d p * Gr.pd i (fun w => G w p) v) := by
  let g := fun z : ℝ × (ℝ × ℝ) => G (Function.update v i z.1) z.2
  let D := fun z => fderiv ℝ g z ((1,0) : ℝ × (ℝ × ℝ))
  have hD : Continuous D := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (x : ℝ) (p : ℝ × ℝ) : HasDerivAt (fun t => g (t,p)) (D (x,p)) x := by
    have h : HasDerivAt (fun t : ℝ => (t,p)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const _ _)
    exact (((hG.differentiable (by simp)) (x,p)).hasFDerivAt).comp_hasDerivAt x h
  have he (p : ℝ × ℝ) : Gr.pd i (fun w => G w p) v = D (v i,p) := (hd _ _).deriv
  simp_rw [he]
  exact ⟨(kernel_deriv_integral d hG.continuous hD hd (v i)).deriv,
    kernel_integrable d (hD.comp (continuous_const.prodMk continuous_id))⟩

end Bost.An.Cn

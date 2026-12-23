module

public import Bost.KK.Bott11.Plane.DiracProduct

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem qCoord_norm (a : ℝ) (ha : 0 < a) : ‖qCoord ℝ a ha‖ ≤ 1 / a ^ 2 :=
  (realLift_norm ℝ _ _).trans (qOp_norm a ha)

theorem rCoord_norm (a : ℝ) (ha : 0 < a) (j : Fin 2) : ‖rCoord ℝ a ha j‖ ≤ 1 / a :=
  (realLift_norm ℝ _ _).trans (rOp_norm a ha j)

theorem reflect_norm_le : ‖reflect ℝ‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by rw [reflect_norm, one_mul]

def spinSingle (i : Spin) : EucL2 ℝ →L[ℝ] HS ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Spin => EucL2 ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Spin => if j = i then ContinuousLinearMap.id ℝ (EucL2 ℝ) else 0)

def spinProj (i : Spin) : HS ℝ →L[ℝ] EucL2 ℝ := PiLp.proj 2 (fun _ : Spin => EucL2 ℝ) i

theorem spinSingle_apply (i : Spin) (x : EucL2 ℝ) (j : Spin) :
    spinSingle i x j = if j = i then x else 0 := by
  change (if j = i then ContinuousLinearMap.id ℝ (EucL2 ℝ) else 0) x = _
  split <;> rfl

theorem tensorMat_eq_sum (A : Matrix Spin Spin ℝ) (T : Op ℝ) :
    tensorMat ℝ A T = ∑ i, ∑ j, A i j • (spinSingle i).comp (T.comp (spinProj j)) := by
  refine ContinuousLinearMap.ext fun y => PiLp.ext fun k => ?_
  simp only [tensorMat_apply, Fin.sum_univ_two, add_apply, smul_apply, comp_apply,
    PiLp.add_apply, PiLp.smul_apply, spinSingle_apply, spinProj, PiLp.proj_apply]
  fin_cases k <;> simp

theorem spinSingle_norm (i : Spin) : ‖spinSingle i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h : spinSingle i x = PiLp.single 2 i x := by
    apply PiLp.ext
    intro j
    rw [spinSingle_apply, PiLp.single_apply]
  rw [h, PiLp.norm_single]

theorem spinProj_norm (i : Spin) : ‖spinProj i‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x i

theorem tensorMat_norm_le (A : Matrix Spin Spin ℝ) (T : Op ℝ) :
    ‖tensorMat ℝ A T‖ ≤ (∑ i, ∑ j, ‖A i j‖) * ‖T‖ := by
  rw [tensorMat_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (spinSingle_norm i) ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (spinProj_norm j) (norm_nonneg T))) (norm_nonneg _)
    zero_le_one).trans_eq ?_
  rw [one_mul, mul_one]

theorem diracQ_norm (a : ℝ) (ha : 0 < a) : ‖diracQ a ha‖ ≤ 2 / a ^ 2 := by
  refine (tensorMat_norm_le _ _).trans ?_
  have h : (∑ i : Spin, ∑ j : Spin, ‖(1 : Matrix Spin Spin ℝ) i j‖) = 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [h, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (qCoord_norm a ha) zero_le_two

theorem diracR_norm (a : ℝ) (ha : 0 < a) : ‖diracR a ha‖ ≤ 4 / a := by
  have hr : ‖rCoord ℝ a ha 1 * reflect ℝ‖ ≤ 1 / a :=
    (norm_mul_le _ _).trans ((mul_le_mul (rCoord_norm a ha 1) reflect_norm_le (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  have hl : ‖lowerRes a ha‖ ≤ 1 / a + 1 / a :=
    (norm_add_le _ _).trans (add_le_add (rCoord_norm a ha 0) hr)
  have hu : ‖upperRes a ha‖ ≤ 1 / a + 1 / a :=
    (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (rCoord_norm a ha 0)) hr)
  have h1 : (∑ i : Spin, ∑ j : Spin, ‖lowerUnit ℝ i j‖) = 1 := by
    simp [Fin.sum_univ_two, lowerUnit]
  have h2 : (∑ i : Spin, ∑ j : Spin, ‖upperUnit ℝ i j‖) = 1 := by
    simp [Fin.sum_univ_two, upperUnit]
  refine (norm_add_le _ _).trans ?_
  have e1 := tensorMat_norm_le (lowerUnit ℝ) (lowerRes a ha)
  have e2 := tensorMat_norm_le (upperUnit ℝ) (upperRes a ha)
  rw [h1, one_mul] at e1
  rw [h2, one_mul] at e2
  refine (add_le_add (e1.trans hl) (e2.trans hu)).trans_eq ?_
  ring

theorem continuous_rCoord (j : Fin 2) : Continuous (fun t => rCoord ℝ (lam t) (lam_pos t) j) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h : Continuous (rFamily j) := continuous_rFamily j
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto t))
  refine front_opNorm_le _ _ (rFamily j u) (rFamily j t) fun x => ?_
  rw [map_sub, rCoord_front, rCoord_front]
  rfl

theorem continuous_diracR : Continuous (fun t => diracR (lam t) (lam_pos t)) := by
  have h0 := continuous_rCoord 0
  have h1 := continuous_rCoord 1
  have hl : Continuous (fun t => lowerRes (lam t) (lam_pos t)) := h0.add (h1.mul continuous_const)
  have hu : Continuous (fun t => upperRes (lam t) (lam_pos t)) := h0.neg.add (h1.mul continuous_const)
  have hT (A : Matrix Spin Spin ℝ) (T : ℝ → Op ℝ) (hT : Continuous T) :
      Continuous (fun t => tensorMat ℝ A (T t)) := by
    simp only [tensorMat_eq_sum]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const_smul (A i j)).comp (continuous_const.clm_comp (hT.clm_comp continuous_const))
  exact (hT _ _ hl).add (hT _ _ hu)

theorem cutoff_rCoord (j : Fin 2) (v : EucL2 ℝ) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) j) b v)
      atTop (𝓝 (coord ℝ j v)) := by
  have he (b : ℝ) : front ℝ (BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) j) b v) =
      BottResolvent.cutoff (𝕜 := ℂ) (rFamily j) b (front ℝ v) := by
    rw [BottResolvent.cutoff_apply _ (continuous_rCoord j), BottResolvent.cutoff_apply _ (continuous_rFamily j)]
    rw [(front ℝ).map_smul_of_tower, ← (front ℝ).intervalIntegral_comp_comm
      (((continuous_rCoord j).clm_apply continuous_const).intervalIntegrable (μ := volume) 0 b)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact rCoord_front _ _ _ _ _
  have h := cutoff_strong_complex j (front ℝ v)
  rw [← coord_front] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h' := tendsto_iff_norm_sub_tendsto_zero.1 h
  refine h'.congr fun b => ?_
  rw [← he, ← map_sub, front_norm]

theorem cutoff_diracR (x : HS ℝ) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x)
      atTop (𝓝 (F ℝ x)) := by
  have hc (i : Spin) : Continuous (fun t => diracR (lam t) (lam_pos t) x i) :=
    (spinProj i).continuous.comp (continuous_diracR.clm_apply continuous_const)
  have hp (b : ℝ) (i : Spin) :
      BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x i =
        (2 / Real.pi : ℝ) • ∫ t in 0..b, diracR (lam t) (lam_pos t) x i := by
    rw [BottResolvent.cutoff_apply _ continuous_diracR]
    change (2 / Real.pi : ℝ) • spinProj i (∫ t in 0..b, diracR (lam t) (lam_pos t) x) = _
    rw [← (spinProj i).intervalIntegral_comp_comm
      ((continuous_diracR.clm_apply continuous_const).intervalIntegrable (μ := volume) 0 b)]
    rfl
  have hr (j : Fin 2) (v : EucL2 ℝ) (b : ℝ) :
      BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) j) b v =
        (2 / Real.pi : ℝ) • ∫ t in 0..b, rCoord ℝ (lam t) (lam_pos t) j v := by
    rw [BottResolvent.cutoff_apply _ (continuous_rCoord j)]
    rfl
  have hi (j : Fin 2) (v : EucL2 ℝ) (b : ℝ) :
      IntervalIntegrable (fun t => rCoord ℝ (lam t) (lam_pos t) j v) volume 0 b :=
    ((continuous_rCoord j).clm_apply continuous_const).intervalIntegrable _ _
  have h0 : Tendsto (fun b : ℝ =>
      BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x 0) atTop (𝓝 (F ℝ x 0)) := by
    have e (b : ℝ) : BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x 0 =
        -BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) 0) b (x 1) +
          BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) 1) b (reflect ℝ (x 1)) := by
      rw [hp, hr, hr]
      have h (t : ℝ) : diracR (lam t) (lam_pos t) x 0 =
          -rCoord ℝ (lam t) (lam_pos t) 0 (x 1) + rCoord ℝ (lam t) (lam_pos t) 1 (reflect ℝ (x 1)) := by
        rw [diracR_apply_zero]
        rfl
      simp only [h]
      have hn : IntervalIntegrable (fun t => -rCoord ℝ (lam t) (lam_pos t) 0 (x 1)) volume 0 b :=
        (hi 0 (x 1) b).neg
      rw [intervalIntegral.integral_add hn (hi 1 _ b), intervalIntegral.integral_neg,
        smul_add, smul_neg]
    have ht : F ℝ x 0 = -coord ℝ 0 (x 1) + coord ℝ 1 (reflect ℝ (x 1)) := by
      rw [F_apply_zero]
      rfl
    simp only [e, ht]
    exact (cutoff_rCoord 0 _).neg.add (cutoff_rCoord 1 _)
  have h1 : Tendsto (fun b : ℝ =>
      BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x 1) atTop (𝓝 (F ℝ x 1)) := by
    have e (b : ℝ) : BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x 1 =
        BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) 0) b (x 0) +
          BottResolvent.cutoff (𝕜 := ℝ) (fun t => rCoord ℝ (lam t) (lam_pos t) 1) b (reflect ℝ (x 0)) := by
      rw [hp, hr, hr]
      have h (t : ℝ) : diracR (lam t) (lam_pos t) x 1 =
          rCoord ℝ (lam t) (lam_pos t) 0 (x 0) + rCoord ℝ (lam t) (lam_pos t) 1 (reflect ℝ (x 0)) := by
        rw [diracR_apply_one]
        rfl
      simp only [h]
      rw [intervalIntegral.integral_add (hi 0 _ b) (hi 1 _ b), smul_add]
    have ht : F ℝ x 1 = coord ℝ 0 (x 0) + coord ℝ 1 (reflect ℝ (x 0)) := by
      rw [F_apply_one]
      rfl
    simp only [e, ht]
    exact (cutoff_rCoord 0 _).add (cutoff_rCoord 1 _)
  have h : Tendsto (fun b : ℝ => WithLp.ofLp
      (BottResolvent.cutoff (𝕜 := ℝ) (fun t => diracR (lam t) (lam_pos t)) b x)) atTop
      (𝓝 (WithLp.ofLp (F ℝ x))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  have h' := ((PiLp.continuous_toLp 2 (fun _ : Spin => EucL2 ℝ)).tendsto _).comp h
  exact h'

end Bost.KK.Bott11.Plane

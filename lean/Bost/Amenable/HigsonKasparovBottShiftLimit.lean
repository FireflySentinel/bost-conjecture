module

public import Bost.Amenable.HigsonKasparovBottPointShift

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem continuous_shiftBottStage (b : RealVec m) : Continuous (shiftBottStage b) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.sub continuous_const))

def bottShiftDifference (b c : RealVec m) : Stage m :=
  stageAffineFunction 1 c (bottTranslationDifference (c-b))

theorem bottShiftDifference_apply (b c : RealVec m) (x : StageSpace m) :
    bottShiftDifference b c x = normalizedBott (shiftBottStage b x)-normalizedBott (shiftBottStage c x) := by
  change stageFiberAction 1 (bottTranslationDifference (c-b) ((stageAffineHomeo 1 c).symm x)) = _
  rw [stageFiberAction_one]
  change normalizedBott (x.1,x.2.1,x.2.2-c+(c-b))-normalizedBott (shiftBottStage c x) = _
  have h : x.2.2-c+(c-b) = x.2.2-b := by abel
  rw [h]
  rfl

theorem norm_bottShiftDifference_le (b c : RealVec m) :
    ‖bottShiftDifference b c‖ ≤ 2*‖c-b‖ := by
  rw [bottShiftDifference,norm_stageAffineFunction]
  exact norm_bottTranslationDifference_le _

theorem bottCutoff_lipschitz (n : ℕ) (x y : ℝ) :
    |bottCutoff n x-bottCutoff n y| ≤ |x-y|/(n+1:ℝ) := by
  unfold bottCutoff
  rw [max_comm 0 _,max_comm 0 _]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  have he : (1-|x|/(n+1:ℝ))-(1-|y|/(n+1:ℝ)) = (|y|-|x|)/(n+1:ℝ) := by ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (n+1:ℝ)),abs_sub_comm |y| |x|]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (by positivity)

theorem bottRadius_shift_difference (b c : RealVec m) (x : StageSpace m) :
    |bottRadius (shiftBottStage b x)-bottRadius (shiftBottStage c x)| ≤ ‖c-b‖ := by
  rw [← norm_bottOp,← norm_bottOp]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have he : shiftBottStage b x = ((shiftBottStage c x).1,(shiftBottStage c x).2.1,(shiftBottStage c x).2.2+(c-b)) := by
    change (x.1,x.2.1,x.2.2-b) = (x.1,x.2.1,x.2.2-c+(c-b))
    have h : x.2.2-c+(c-b) = x.2.2-b := by abel
    rw [h]
  rw [he,norm_bottOp_translation_difference]

theorem tendsto_stage_shift_approximant_difference (b c : RealVec m) :
    Tendsto (fun n => stageAffineFunction 1 b (bottFunction (bottApproximant n))-
      stageAffineFunction 1 c (bottFunction (bottApproximant n))) atTop (𝓝 (bottShiftDifference b c)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let D := bottShiftDifference b c
  let K := {x : StageSpace m | ε/8 ≤ ‖D x‖}
  have hK : IsCompact K := Bost.Analytic.isCompact_c0_superlevel D (by positivity)
  obtain ⟨R,hR⟩ := hK.bddAbove_image ((continuous_bottRadius m).comp (continuous_shiftBottStage b)).continuousOn
  let M := max 0 R
  have h₁ : Tendsto (fun n : ℕ => M*‖D‖/(n+1:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖D‖)
    simpa only [mul_one_div,mul_zero] using h
  have h₂ : Tendsto (fun n : ℕ => ‖c-b‖/(n+1:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖c-b‖
    simpa only [mul_one_div,mul_zero] using h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h₁.eventually (gt_mem_nhds (show ε/4>0 from by positivity))).and
    (h₂.eventually (gt_mem_nhds (show ε/4>0 from by positivity))))
  refine ⟨N,fun n hn => ?_⟩
  change dist (stageAffineFunction 1 b (bottFunction (bottApproximant n))-
    stageAffineFunction 1 c (bottFunction (bottApproximant n))).toBCF D.toBCF < ε
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [dist_eq_norm]
  change ‖stageAffineFunction 1 b (bottFunction (bottApproximant n)) x-
    stageAffineFunction 1 c (bottFunction (bottApproximant n)) x-D x‖ ≤ ε/2
  rw [stageAffineFunction_bottApproximant,stageAffineFunction_bottApproximant,bottShiftDifference_apply]
  let p := normalizedBott (shiftBottStage b x)
  let q := normalizedBott (shiftBottStage c x)
  let r := bottRadius (shiftBottStage b x)
  let s := bottRadius (shiftBottStage c x)
  let a₁ := bottCutoff n r
  let a₂ := bottCutoff n s
  have he : a₁ • p-a₂ • q-(p-q) = (a₁-1) • (p-q)+(a₁-a₂) • q := by
    apply ContinuousLinearMap.ext
    intro v
    change a₁ • p v-a₂ • q v-(p v-q v) = (a₁-1) • (p v-q v)+(a₁-a₂) • q v
    rw [sub_smul,sub_smul,smul_sub,smul_sub,one_smul,one_smul]
    abel
  change ‖a₁ • p-a₂ • q-(p-q)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hterm₂ : |a₁-a₂| *‖q‖ ≤ ‖c-b‖/(n+1:ℝ) := by
    have hr := bottRadius_shift_difference b c x
    refine (mul_le_mul ((bottCutoff_lipschitz n r s).trans (div_le_div_of_nonneg_right hr (by positivity)))
      (norm_normalizedBott_le _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm₁ : |a₁-1| *‖p-q‖ ≤ ε/4 := by
    by_cases hx : x ∈ K
    · have hr : r ≤ M := (hR (mem_image_of_mem _ hx)).trans (le_max_right _ _)
      have hcut := bottCutoff_error n r
      rw [abs_of_nonneg (bottRadius_nonneg _)] at hcut
      have hD : ‖p-q‖ ≤ ‖D‖ := by
        rw [← show D x=p-q from bottShiftDifference_apply b c x]
        exact D.toBCF.norm_coe_le_norm x
      refine (mul_le_mul (hcut.trans (div_le_div_of_nonneg_right hr (by positivity))) hD (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact (hN n hn).1.le
    · have hD : ‖p-q‖ < ε/8 := by
        rw [← show D x=p-q from bottShiftDifference_apply b c x]
        exact lt_of_not_ge hx
      have hcut : |a₁-1| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (bottCutoff_le_one n r)),neg_sub]
        linarith [bottCutoff_nonneg n r]
      exact (mul_le_mul hcut hD.le (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; linarith)
  linarith [hterm₁,hterm₂,(hN n hn).2]

end Bost.Amenable.HigsonKasparov

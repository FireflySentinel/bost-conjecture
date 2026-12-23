module

public import Bost.Almost.GraphInterpolationWeight

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P)

private theorem graphWeightRatioFun_sub_bound {t u : I} (ht : 0 < t.val) (hu : 0 < u.val)
    {r : ℝ} (hr : 0 ≤ r) : |graphWeightRatioFun t r-graphWeightRatioFun u r| ≤ |t.val-u.val| *r/(t.val*u.val) := by
  let a := (1-t.val)*r+t.val
  let b := (1-u.val)*r+u.val
  have ha : t.val ≤ a := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2) hr)
  have hb : u.val ≤ b := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr u.property.2) hr)
  have hpa : 0 < a := ht.trans_le ha
  have hpb : 0 < b := hu.trans_le hb
  have he : graphWeightRatioFun t r-graphWeightRatioFun u r=(u.val-t.val)*r/(a*b) := by
    rw [graphWeightRatioFun,graphWeightRatioFun,ite_eq_right ht.ne',ite_eq_right hu.ne']
    change ((1-t.val)*r)/a-((1-u.val)*r)/b=(u.val-t.val)*r/(a*b)
    field_simp [hpa.ne',hpb.ne']
    dsimp only [a,b]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg hr,abs_sub_comm t.val u.val,abs_of_pos (mul_pos hpa hpb)]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hr) (mul_pos ht hu)
    (mul_le_mul ha hb hu.le hpa.le)

include hP in
theorem graphWeightRatio_sub_norm {t u : I} (ht : 0 < t.val) (hu : 0 < u.val) :
    ‖graphWeightRatio P t-graphWeightRatio P u‖ ≤ |t.val-u.val| *‖P‖/(t.val*u.val) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (graphWeightRatio P t-graphWeightRatio P u) 0,norm_zero]
    positivity
  rw [graphWeightRatio,graphWeightRatio,← cfc_sub (a := P) _ _
    (graphWeightRatioFun_continuousOn P hP t) (graphWeightRatioFun_continuousOn P hP u)]
  apply norm_cfc_le (by positivity)
  intro r hr
  have h := spectrum_nonneg_of_nonneg hP hr
  have hR : r ≤ ‖P‖ := (le_abs_self r).trans (by rw [← Real.norm_eq_abs]; exact spectrum.norm_le_norm_of_mem hr)
  rw [Real.norm_eq_abs]
  exact (graphWeightRatioFun_sub_bound ht hu h).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (abs_nonneg _)) (mul_nonneg ht.le hu.le))

include hP in
theorem graphWeightRatio_continuousAt {t : I} (ht : 0 < t.val) : ContinuousAt (graphWeightRatio P) t := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let f : I → ℝ := fun u => |u.val-t.val| *‖P‖/(u.val*t.val)
  have hc : ContinuousAt f t := ((continuous_subtype_val.sub continuous_const).abs.mul continuous_const).continuousAt.div
    ((continuous_subtype_val.mul continuous_const).continuousAt) (mul_ne_zero ht.ne' ht.ne')
  have hf : f t=0 := by dsimp only [f]; rw [sub_self,abs_zero,zero_mul,zero_div]
  have hlim : Tendsto f (𝓝 t) (𝓝 0) := hf ▸ hc
  have htlim : ∀ᶠ u : I in 𝓝 t, 0 < u.val := (continuous_subtype_val.tendsto t).eventually (Ioi_mem_nhds ht)
  filter_upwards [hlim.eventually_lt_const hε,htlim] with u hu hup
  rw [dist_eq_norm]
  exact (graphWeightRatio_sub_norm P hP hup ht).trans_lt hu

include hP in
theorem graphWeightRatio_apply_continuousAt_zero (hI : Function.Injective P) (x : E) :
    ContinuousAt (fun t => graphWeightRatio P t x) 0 := by
  have hd := denseRange_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg hP) hI
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,⟨y,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp (hd x) (ε/4) (by positivity)
  let f : I → ℝ := fun t => t.val/(1-t.val)*‖y‖
  have hc : ContinuousAt f 0 := by
    apply ContinuousAt.mul _ continuousAt_const
    exact continuous_subtype_val.continuousAt.div (continuous_const.sub continuous_subtype_val).continuousAt (by norm_num)
  have hf : f 0=0 := by norm_num [f]
  have hlim : Tendsto f (𝓝 0) (𝓝 0) := hf ▸ hc
  have htl : ∀ᶠ t : I in 𝓝 0, t.val<1 := (continuous_subtype_val.tendsto 0).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlim.eventually_lt_const (show 0 < ε/2 by positivity),htl] with t ht hlt
  rw [dist_eq_norm,graphWeightRatio_zero P hP]
  change ‖graphWeightRatio P t x-x‖ < ε
  let B := graphWeightRatio P t
  have hB := graphWeightRatio_norm P hP t
  have hp : ‖B (P y)-P y‖ ≤ f t := by
    have he := congrArg (fun T : E →L[ℂ] E => T y) (graphWeightRatio_sub_one_mul P hP t hlt)
    change B (P y)-P y = -(t.val/(1-t.val)) • B y at he
    rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
    exact mul_le_mul_of_nonneg_left ((B.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hB))
      (div_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
  have he : B x-x=B (x-P y)+(B (P y)-P y)+(P y-x) := by rw [map_sub]; abel
  rw [he]
  rw [dist_eq_norm] at hz
  have h₁ : ‖B (x-P y)‖ ≤ ‖x-P y‖ := ((B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB))
  exact (norm_add_le _ _).trans_lt (((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hp)) le_rfl)).trans_lt (by rw [norm_sub_rev (P y) x]; linarith))

include hP in
theorem graphWeightRatio_stronglyContinuous (hI : Function.Injective P) (x : E) :
    Continuous fun t => graphWeightRatio P t x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t=0
  · exact ht ▸ graphWeightRatio_apply_continuousAt_zero P hP hI x
  · have hpos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    exact (graphWeightRatio_continuousAt P hP hpos).clm_apply continuousAt_const

end Bost.Lafforgue.Dirac

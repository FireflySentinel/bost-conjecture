module

public import Bost.LocallyCompact.CosetLayerEnergy
public import Bost.An.Pf.HS

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Bost.LocallyCompact

variable {T J : Type*} [MeasurableSpace T] [Fintype J] {ν : Measure T}

theorem sq_integral_mul_le {f g : T → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ t, f t*g t ∂ν)^2 ≤ (∫ t, (f t)^2 ∂ν)*(∫ t, (g t)^2 ∂ν) := by
  rw [← Bost.An.inner_toLp hf hg, ← Bost.An.norm_toLp_sq hf, ← Bost.An.norm_toLp_sq hg, ← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

theorem terminalVelocity_sq_le (w dw : T → ℝ) (Y : T → J → ℝ) (M : J → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw₀ : ∀ t, w t = 0 → dw t = 0)
    (hF : MemLp (fun t => dw t/Real.sqrt (w t)) 2 ν)
    (hW : ∀ i, MemLp (fun t => Real.sqrt (w t)*(Y t i-M i)) 2 ν) :
    (∑ i, (∫ t, dw t*(Y t i-M i) ∂ν)^2) ≤
      (∫ t, (dw t)^2/w t ∂ν) * ∑ i, ∫ t, w t*(Y t i-M i)^2 ∂ν := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he (t : T) :
      (dw t/Real.sqrt (w t))*(Real.sqrt (w t)*(Y t i-M i)) = dw t*(Y t i-M i) := by
    by_cases hh : w t = 0
    · simp [hw₀ t hh]
    · rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hw t) (Ne.symm hh)))]
  have hs := sq_integral_mul_le hF (hW i)
  simpa only [he,div_pow,mul_pow,Real.sq_sqrt (hw _)] using hs

omit [Fintype J] in
theorem terminalVelocity_center (dw : T → ℝ) (Y : T → J → ℝ) (M : J → ℝ)
    (hdw : Integrable dw ν) (hzero : (∫ t, dw t ∂ν) = 0)
    (hprod : ∀ i, Integrable (fun t => dw t*Y t i) ν) (i : J) :
    (∫ t, dw t*Y t i ∂ν) = ∫ t, dw t*(Y t i-M i) ∂ν := by
  simp_rw [mul_sub]
  rw [integral_sub (hprod i) (hdw.mul_const _),integral_mul_const,hzero,zero_mul,sub_zero]

theorem terminalVariance_eq (w : T → ℝ) (Y : T → J → ℝ) (M : J → ℝ)
    (hw : Integrable w ν) (hprob : (∫ t, w t ∂ν) = 1)
    (hY : ∀ i, Integrable (fun t => w t*Y t i) ν)
    (hY₂ : ∀ i, Integrable (fun t => w t*(Y t i)^2) ν)
    (hM : ∀ i, (∫ t, w t*Y t i ∂ν) = M i) :
    (∑ i, ∫ t, w t*(Y t i-M i)^2 ∂ν) =
      (∑ i, ∫ t, w t*(Y t i)^2 ∂ν) - ∑ i, (M i)^2 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm (t : T) : w t*(Y t i-M i)^2 =
      w t*(Y t i)^2-(2*M i)*(w t*Y t i)+(M i)^2*w t := by ring
  have hA := integral_add ((hY₂ i).sub ((hY i).const_mul (2*M i))) (hw.const_mul ((M i)^2))
  have hS := integral_sub (hY₂ i) ((hY i).const_mul (2*M i))
  simp only [Pi.sub_apply] at hA hS
  simp_rw [hterm]
  rw [hA,hS,integral_const_mul,integral_const_mul,hM,hprob]
  ring

theorem hasDerivAt_terminalConvolution (w dw Y : ℝ → ℝ) (x r C B : ℝ) (_ : 0 ≤ r)
    (hder : ∀ t, HasDerivAt w (dw t) t) (hwp : Continuous dw)
    (hzero : ∀ t, r < |t| → w t = 0) (hdzero : ∀ t, r < |t| → dw t = 0)
    (hw : ∀ t, |dw t| ≤ C) (hY : Measurable Y) (hYB : ∀ t, |Y t| ≤ B) :
    HasDerivAt (fun s => ∫ t, w (s-t)*Y t)
      (∫ t, dw (x-t)*Y t) x := by
  let U := Icc (x-1) (x+1)
  let V := Icc (x-r-1) (x+r+1)
  let F := fun s t : ℝ => w (s-t)*Y t
  let F' := fun t : ℝ => dw (x-t)*Y t
  let ρ := volume.restrict V
  have hU : U ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hx : x ∈ U := by constructor <;> linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hw x)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hYB x)
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hF (s : ℝ) : Measurable (F s) :=
    (hc.measurable.comp (measurable_const.sub measurable_id)).mul hY
  have hF' : Measurable F' := (hwp.measurable.comp (measurable_const.sub measurable_id)).mul hY
  have hsep (s t : ℝ) (hs : s ∈ U) (ht : t ∉ V) : r < |s-t| := by
    rw [lt_abs]
    rcases not_and_or.mp ht with h | h
    · exact Or.inl (by linarith [hs.1,lt_of_not_ge h])
    · exact Or.inr (by linarith [hs.2,lt_of_not_ge h])
  have hi (s : ℝ) (hs : s ∈ U) : (∫ t, F s t ∂ρ) = ∫ t, F s t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [F,hzero _ (hsep s t hs ht)]
  have hi' : (∫ t, F' t ∂ρ) = ∫ t, F' t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [F',hdzero _ (hsep x t hx ht)]
  let : IsFiniteMeasure ρ := ⟨by simp [ρ,V]⟩
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := x-(x+r+1)) (b := x-(x-r-1))).exists_bound_of_continuousOn
    hc.continuousOn
  have hint : Integrable (F x) ρ := by
    refine (integrable_const (max 0 D*B)).mono' (hF x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    change t ∈ V at ht
    have hh : x-t ∈ Icc (x-(x+r+1)) (x-(x-r-1)) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    exact (norm_mul_le _ _).trans (mul_le_mul ((hD _ hh).trans (le_max_right _ _))
      (by simpa only [Real.norm_eq_abs] using hYB t) (norm_nonneg _) (le_max_left _ _))
  have hder' (s t : ℝ) : HasDerivAt (fun y => F y t) (dw (s-t)*Y t) s := by
    simpa only [F,Function.comp_def, mul_one] using
      (((hder (s-t)).comp s ((hasDerivAt_id' s).sub_const t)).mul_const (Y t))
  have HH := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ρ) (F := F) (F' := fun s t => dw (s-t)*Y t) (bound := fun _ => C*B) hU
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hint hF'.aestronglyMeasurable
    (Eventually.of_forall fun t s _ => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hw _) (hYB _) (abs_nonneg _) hC)
    (integrable_const _) (Eventually.of_forall fun t s _ => hder' s t)).2
  rw [← hi']
  have hU' : ∀ᶠ s in 𝓝 x, s ∈ U := hU
  exact HH.congr_of_eventuallyEq (hU'.mono fun s hs => (hi s hs).symm)

end Bost.LocallyCompact

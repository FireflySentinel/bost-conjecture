module

public import Bost.LocallyCompact.CosetSamplingBound

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter

namespace Bost.LocallyCompact

theorem integral_strip_product_le (K : ℝ × ℝ → ℝ) (F H : ℝ → ℝ)
    {δ C B : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (_ : 0 ≤ B)
    (hK : ∀ z, |K z| ≤ C) (hzero : ∀ t u, δ < |t-u| → K (t,u) = 0)
    (hF : Integrable F) (hFn : ∀ t, 0 ≤ F t) (hH : ∀ t, H t ∈ Icc 0 B)
    (hI : Integrable (fun z : ℝ × ℝ => (abs (K z))*F z.1*H z.2)) :
    (∫ z : ℝ × ℝ, (abs (K z))*F z.1*H z.2) ≤ C*B*(2*δ)*(∫ t, F t) := by
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod _ hI]
  have he : ∀ᵐ t : ℝ, (∫ u, (abs (K (t,u)))*F t*H u) ≤ C*B*(2*δ)*F t := by
    filter_upwards [hI.prod_right_ae] with t ht
    let L := Icc (t-δ) (t+δ)
    have hi : Integrable (L.indicator (fun _ => C*B*F t)) :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    have he (u : ℝ) : (abs (K (t,u)))*F t*H u ≤ L.indicator (fun _ => C*B*F t) u := by
      by_cases hu : u ∈ L
      · rw [indicator_of_mem hu]
        calc
          _ ≤ C*F t*B := mul_le_mul (mul_le_mul_of_nonneg_right (hK (t,u)) (hFn t))
            (hH u).2 (hH u).1 (mul_nonneg hC (hFn t))
          _ = _ := by ring
      · have hl : δ < |t-u| := by
          rw [lt_abs]
          rcases not_and_or.mp hu with hu | hu
          · exact Or.inl (by linarith [lt_of_not_ge hu])
          · exact Or.inr (by linarith [lt_of_not_ge hu])
        simp [hzero t u hl,indicator_of_notMem hu]
    have hm := integral_mono ht hi he
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (show 0 ≤ t+δ-(t-δ) by linarith),smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  have h := integral_mono_ae hI.integral_prod_left (hF.const_mul (C*B*(2*δ))) he
  rwa [integral_const_mul] at h

theorem integral_strip_product_swap_le (K : ℝ × ℝ → ℝ) (F H : ℝ → ℝ)
    {δ C B : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : ∀ z, |K z| ≤ C) (hzero : ∀ t u, δ < |t-u| → K (t,u) = 0)
    (hF : Integrable F) (hFn : ∀ t, 0 ≤ F t) (hH : ∀ t, H t ∈ Icc 0 B)
    (hI : Integrable (fun z : ℝ × ℝ => (abs (K z))*H z.1*F z.2)) :
    (∫ z : ℝ × ℝ, (abs (K z))*H z.1*F z.2) ≤ C*B*(2*δ)*(∫ t, F t) := by
  have hI' : Integrable (fun z : ℝ × ℝ => (abs (K z.swap))*F z.1*H z.2) := by
    rw [Measure.volume_eq_prod] at hI ⊢
    refine hI.swap.congr (ae_of_all _ fun z => ?_)
    change |K z.swap| * H z.2 * F z.1 = _
    ring
  have hzero' (t u : ℝ) (h : δ < |t-u|) : K (u,t) = 0 :=
    hzero u t (by rwa [abs_sub_comm])
  have h := integral_strip_product_le (fun z => K z.swap) F H hδ hC hB
    (fun z => hK z.swap) hzero' hF hFn hH hI'
  rw [Measure.volume_eq_prod] at h ⊢
  rw [← integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z : ℝ × ℝ => (abs (K z))*H z.1*F z.2)]
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) h
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem integral_sampledTimeWeight_product_le {d C B : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hbound : σ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (F H : ℝ → ℝ) (hF : Integrable F) (hFn : ∀ t, 0 ≤ F t) (hH : ∀ t, H t ∈ Icc 0 B)
    (hI : Integrable (fun z : ℝ × ℝ => (abs (sampledTimeWeight d σ z))*F z.1*H z.2)) :
    (∫ z : ℝ × ℝ, (abs (sampledTimeWeight d σ z))*F z.1*H z.2) ≤ C*B*(4*d)*(∫ t, F t) := by
  let : Fact (0 < d) := ⟨hd⟩
  have hzero (t u : ℝ) (ht : 2*d < |t-u|) : sampledTimeWeight d σ (t,u) = 0 :=
    connectionTimeKernel_zero_of_far σ (timeSample d) (Bost.An.Cn.mo d)
      (fun _ hu => Bost.An.Cn.mo_zero hd hu.le) (ae_timeSample_mem_Icc hd) ht
  exact (integral_strip_product_le (sampledTimeWeight d σ) F H (show 0 ≤ 2*d by positivity)
    hC hB (abs_sampledTimeWeight_le hd hC σ hbound) hzero hF hFn hH hI).trans_eq (by ring)

end Bost.LocallyCompact

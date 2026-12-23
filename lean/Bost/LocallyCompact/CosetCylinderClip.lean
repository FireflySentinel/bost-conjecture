module

public import Bost.LocallyCompact.CosetCylinder
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

def smoothLeftClip (a δ t : ℝ) : ℝ :=
  a+(t-a)*Real.smoothTransition ((t-a)/δ)

theorem contDiff_smoothLeftClip (a δ : ℝ) : ContDiff ℝ ∞ (smoothLeftClip a δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

theorem smoothLeftClip_eq_left {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    smoothLeftClip a δ t = a := by
  rw [smoothLeftClip,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le),
    mul_zero,add_zero]

theorem smoothLeftClip_eq_self {a δ t : ℝ} (hδ : 0 < δ) (ht : a+δ ≤ t) :
    smoothLeftClip a δ t = t := by
  rw [smoothLeftClip,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)),mul_one]
  ring

theorem le_smoothLeftClip {a δ t : ℝ} (hδ : 0 < δ) : a ≤ smoothLeftClip a δ t := by
  by_cases ht : t ≤ a
  · rw [smoothLeftClip_eq_left hδ ht]
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (Real.smoothTransition.nonneg _))

theorem smoothLeftClip_le_self {a δ t : ℝ} (ht : a ≤ t) : smoothLeftClip a δ t ≤ t := by
  unfold smoothLeftClip
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht) (Real.smoothTransition.le_one ((t-a)/δ))]

theorem monotone_smoothLeftClip (a : ℝ) {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothLeftClip a δ) := by
  intro s t hst
  by_cases hs : s ≤ a
  · rw [smoothLeftClip_eq_left hδ hs]
    exact le_smoothLeftClip hδ
  · have ht : a ≤ t := (le_of_not_ge hs).trans hst
    unfold smoothLeftClip
    exact add_le_add le_rfl (mul_le_mul (sub_le_sub_right hst a)
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hδ.le))
      (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ht))

theorem cylinderTest_smoothLeftClip {L J : Type*} [Fintype L] [Fintype J] {a δ : ℝ}
    (hδ : 0 < δ) (φ : ℝ → ℝ) (hφ : ∀ s ≤ a+δ, φ s = 0)
    (b : J → ℝ) (jump : L → J → ℝ) (v : L → ℝ) (j : J) :
    cylinderTest φ b jump (smoothLeftClip a δ ∘ v) j = cylinderTest φ b jump v j := by
  classical
  unfold cylinderTest
  apply integral_congr_ae
  refine ae_of_all _ (fun s => ?_)
  by_cases hs : s ≤ a+δ
  · simp only [hφ s hs,zero_mul]
  · apply congrArg (fun x : ℝ => φ s*x)
    unfold stepChart
    apply congrArg (fun x : ℝ => b j+x)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a+δ ≤ v i
    · simp only [Function.comp_apply,smoothLeftClip_eq_self hδ hi]
    · have hv : v i ≤ s := (le_of_not_ge hi).trans (le_of_not_ge hs)
      have hclip : smoothLeftClip a δ (v i) ≤ s := by
        by_cases h : v i ≤ a
        · rw [smoothLeftClip_eq_left hδ h]
          linarith
        · exact (smoothLeftClip_le_self (le_of_not_ge h)).trans hv
      simp only [Function.comp_apply,ite_eq_left hclip,ite_eq_left hv]

end Bost.LocallyCompact

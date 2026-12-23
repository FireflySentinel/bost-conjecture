module

public import Bost.Lafforgue.Poincare.EquivariantConvDerivative
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue.GraphCutoff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def scaledBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : V) := ⟨r,2*r,hr,by linarith⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem scaledBump_eq_cut (r : ℝ) (hr : 0 < r) : ⇑(scaledBump (V := V) r hr) = cut r := by
  funext x
  rw [ContDiffBump.apply,cut,ContDiffBump.apply]
  have he : (2*r)/r = (2:ℝ) := by field_simp
  simp only [scaledBump,bump,sub_zero,inv_one,one_smul,div_one]
  rw [he]

theorem scaledBump_integral_le (r : ℝ) (hr : 0 < r) :
    (∫ x, scaledBump (V := V) (2*r) (by positivity) x ∂volume) ≤
      (4:ℝ) ^ Module.finrank ℝ V * (∫ x, scaledBump (V := V) r hr x ∂volume) := by
  let φ := scaledBump (V := V) r hr
  let ψ := scaledBump (V := V) (2*r) (by positivity)
  calc ∫ x, ψ x ∂volume ≤ volume.real (Metric.closedBall 0 ψ.rOut) := ψ.integral_le_measure_closedBall volume
    _ = (4:ℝ)^Module.finrank ℝ V * volume.real (Metric.closedBall (0 : V) r) := by
      have he : ψ.rOut = 4*r := by dsimp [ψ,scaledBump]; ring
      rw [he,addHaar_real_closedBall' _ _ (by positivity),addHaar_real_closedBall' _ _ hr.le,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (φ.measure_closedBall_le_integral volume) (by positivity)

theorem normed_scaledBump_fderiv_majorant : ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ) (hr : 0 < r) (z : V),
    ‖z‖ * ‖fderiv ℝ ((scaledBump (V := V) r hr).normed volume) z‖ ≤
      B * (scaledBump (V := V) (2*r) (by positivity)).normed volume z := by
  obtain ⟨K,hK,hcut⟩ := exists_norm_fderiv_cut_le (V := V)
  refine ⟨2*K*(4:ℝ)^Module.finrank ℝ V,by positivity,fun r hr z => ?_⟩
  let φ := scaledBump (V := V) r hr
  let ψ := scaledBump (V := V) (2*r) (by positivity)
  let I : ℝ := ∫ x, φ x ∂volume
  let J : ℝ := ∫ x, ψ x ∂volume
  have hI : 0 < I := φ.integral_pos
  have hJ : 0 < J := ψ.integral_pos
  by_cases hz : ‖z‖ ≤ 2*r
  · have he : φ.normed volume = fun x => I⁻¹ • cut r x := by
      funext x
      rw [ContDiffBump.normed_def,show φ x = cut r x from congrFun (scaledBump_eq_cut r hr) x]
      simp only [smul_eq_mul,I,div_eq_mul_inv,mul_comm]
    have hD : fderiv ℝ (φ.normed volume) z = I⁻¹ • fderiv ℝ (cut r) z := by
      rw [he]; exact fderiv_const_smul ((contDiff_cut r).differentiable (by simp) z) (I⁻¹)
    have hψ : ψ.normed volume z = J⁻¹ := by
      rw [ContDiffBump.normed_def,ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)]
      exact one_div J
    change ‖z‖ * ‖fderiv ℝ (φ.normed volume) z‖ ≤ _ * ψ.normed volume z
    rw [hD,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hI.le),hψ]
    have h1 : ‖fderiv ℝ (cut r) z‖ ≤ K*r⁻¹ := hcut r hr z
    have h2 : J ≤ (4:ℝ)^Module.finrank ℝ V * I := scaledBump_integral_le r hr
    calc _ ≤ (2*r) * (I⁻¹ * (K*r⁻¹)) := mul_le_mul hz (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hI.le)) (by positivity) (by positivity)
      _ = 2*K/I := by field_simp
      _ ≤ _ := by
        rw [← div_eq_mul_inv,div_le_div_iff₀ hI hJ]
        have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*K by positivity)
        nlinarith
  · have h0 : fderiv ℝ (φ.normed volume) z = 0 := by
      apply fderiv_of_notMem_tsupport
      rw [φ.tsupport_normed_eq]
      exact fun h => hz (mem_closedBall_zero_iff.mp h)
    rw [show fderiv ℝ ((scaledBump (V := V) r hr).normed volume) z = 0 from h0,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (ψ.nonneg_normed z)

end Bost.Lafforgue.GraphCutoff

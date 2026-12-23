module

public import Bost.Almost.DiracCliffordConvolutionCommutator
public import Bost.Lafforgue.Poincare.EquivariantSmoothConvLp
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance cliffordLocalBoundReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

private theorem bumpConv_norm_nonneg (φ : ContDiffBump (0 : V)) (f : L2) (x : V) :
    0 ≤ bumpConv φ (fun y => ‖f y‖) x := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (φ.nonneg_normed _) (norm_nonneg _)

private theorem ofReal_bumpConv_norm (φ : ContDiffBump (0 : V)) (f : L2) (x : V) :
    ENNReal.ofReal (bumpConv φ (fun y => ‖f y‖) x) =
      ∫⁻ z, ENNReal.ofReal (φ.normed volume z)*‖f (x-z)‖ₑ ∂volume := by
  have hf := ((Lp.memLp f).locallyIntegrable (show 1 ≤ (2:ℝ≥0∞) by norm_num)).mono_measure C.volume_le_vol
  have hfn : LocallyIntegrable (fun y => ‖f y‖) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).norm
  have hi := ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous hfn x).integrable
  change ENNReal.ofReal (∫ z, φ.normed volume z * ‖f (x-z)‖ ∂volume) = _
  change Integrable (fun z => φ.normed volume z * ‖f (x-z)‖) volume at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_nonneg (φ.nonneg_normed _) (norm_nonneg _))]
  exact lintegral_congr fun z => by rw [ENNReal.ofReal_mul (φ.nonneg_normed _),ofReal_norm]

theorem local_bumpConv_norm_sq {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hDensity : ∀ x y : V, ‖x‖ ≤ R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y)
    (φ : ContDiffBump (0 : V)) (hφ : φ.rOut ≤ δ) (f : L2) :
    ∫⁻ x in Metric.closedBall (0:V) R, (ENNReal.ofReal (bumpConv φ (fun y => ‖f y‖) x))^2 ∂C.vol ≤
      2*∫⁻ x, ‖f x‖ₑ^2 ∂C.vol := by
  rw [show (fun x => (ENNReal.ofReal (bumpConv φ (fun y => ‖f y‖) x))^2) =
    (fun x => (∫⁻ z, ENNReal.ofReal (φ.normed volume z)*‖f (x-z)‖ₑ ∂volume)^2) by
    funext x; rw [C.ofReal_bumpConv_norm]]
  have hh := C.conv_lintegral_local hδ hδ1 hDensity φ hφ (fun x => ‖f x‖ₑ)
    (Lp.stronglyMeasurable f).measurable.enorm 2 (by norm_num)
  simpa only [ENNReal.rpow_ofNat] using hh

private theorem lp_norm_square_lintegral (f : L2) :
    ‖f‖^2 = (∫⁻ x, ‖f x‖ₑ^2 ∂C.vol).toReal := by
  rw [Lp.norm_def,← ENNReal.toReal_pow,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one]

theorem local_bumpConv_double_bound {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hDensity : ∀ x y : V, ‖x‖ ≤ R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y)
    (φ ψ : ContDiffBump (0 : V)) (hφ : φ.rOut ≤ δ) (hψ : ψ.rOut ≤ δ)
    (f g : L2) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ᵐ x ∂C.vol, ‖g x‖ ≤ if ‖x‖ ≤ R then
      K*(bumpConv φ (fun y => ‖f y‖) x+bumpConv ψ (fun y => ‖f y‖) x) else 0) :
    ‖g‖ ≤ 4*K*‖f‖ := by
  let A := fun x => ENNReal.ofReal (bumpConv φ (fun y => ‖f y‖) x)
  let B := fun x => ENNReal.ofReal (bumpConv ψ (fun y => ‖f y‖) x)
  let I := ∫⁻ x, ‖f x‖ₑ ^ 2 ∂C.vol
  let F := Metric.closedBall (0:V) R
  have ha := C.local_bumpConv_norm_sq hδ hδ1 hDensity φ hφ f
  have hb' := C.local_bumpConv_norm_sq hδ hδ1 hDensity ψ hψ f
  have hI : I ≠ ∞ := by
    have hf : eLpNorm (f : V → H) 2 C.vol < ∞ := Lp.memLp f
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)] at hf
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] at hf
    change I ^ (1/2:ℝ) < ∞ at hf
    intro h
    rw [h,ENNReal.top_rpow_of_pos (by norm_num)] at hf
    exact (lt_irrefl _ hf)
  have hlin : ∫⁻ x, ‖g x‖ₑ^2 ∂C.vol ≤ ENNReal.ofReal (8*K^2)*I := by
    calc
      _ ≤ ∫⁻ x, F.indicator (fun x => ENNReal.ofReal (2*K^2)*(A x^2+B x^2)) x ∂C.vol := by
        apply lintegral_mono_ae
        filter_upwards [hb] with x hx
        by_cases h : ‖x‖ ≤ R
        · rw [ite_eq_left h] at hx
          rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
          have hA := C.bumpConv_norm_nonneg φ f x
          have hB := C.bumpConv_norm_nonneg ψ f x
          have he : ‖g x‖^2 ≤ 2*K^2*((bumpConv φ (fun y => ‖f y‖) x)^2+(bumpConv ψ (fun y => ‖f y‖) x)^2) := by
            nlinarith [mul_le_mul hx hx (norm_nonneg (g x)) (by positivity : 0 ≤ K*(bumpConv φ (fun y => ‖f y‖) x+bumpConv ψ (fun y => ‖f y‖) x)),
              sq_nonneg (K*(bumpConv φ (fun y => ‖f y‖) x-bumpConv ψ (fun y => ‖f y‖) x))]
          rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
          apply (ENNReal.ofReal_le_ofReal he).trans_eq
          simp only [A,B,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K^2),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ENNReal.ofReal_pow hA,ENNReal.ofReal_pow hB]
        · rw [ite_eq_right h] at hx
          rw [indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.mp h'))]
          rw [← ofReal_norm,le_antisymm hx (norm_nonneg _),ENNReal.ofReal_zero,zero_pow (by norm_num)]
      _ = ENNReal.ofReal (2*K^2)*(∫⁻ x in F,A x^2+B x^2 ∂C.vol) := by
        rw [lintegral_indicator measurableSet_closedBall,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2*K^2)*((∫⁻ x in F,A x^2 ∂C.vol)+(∫⁻ x in F,B x^2 ∂C.vol)) := by
        rw [lintegral_add_left]
        exact ((ENNReal.measurable_ofReal.comp (bumpConv_smooth φ (locallyIntegrable_iff.mpr fun K hK =>
          ((((Lp.memLp f).locallyIntegrable (show 1 ≤ (2:ℝ≥0∞) by norm_num)).mono_measure C.volume_le_vol).integrableOn_isCompact hK).norm)).continuous.measurable).pow_const _)
      _ ≤ ENNReal.ofReal (2*K^2)*(2*I+2*I) := mul_le_mul_right (add_le_add ha hb') _
      _ = ENNReal.ofReal (8*K^2)*I := by
        have he : ENNReal.ofReal (8*K^2) = 4*ENNReal.ofReal (2*K^2) := by
          rw [show 8*K^2 = 4*(2*K^2) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
        rw [he]
        ring
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hlin
  rw [← C.lp_norm_square_lintegral g,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← C.lp_norm_square_lintegral f] at hs
  have hh : ‖g‖^2 ≤ (4*K*‖f‖)^2 := by nlinarith [sq_nonneg (K*‖f‖)]
  exact (sq_le_sq₀ (norm_nonneg g) (show 0 ≤ 4*K*‖f‖ by positivity)).mp hh

end Bost.Lafforgue.Chart

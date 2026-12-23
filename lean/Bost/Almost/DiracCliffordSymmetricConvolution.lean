module

public import Bost.Almost.DiracCliffordConvolutionCommutator
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem bumpConv_inner_swap (φ : ContDiffBump (0 : V)) {f g : V → E}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x, ⟪bumpConv φ f x,g x⟫_ℂ ∂volume =
      ∫ x, ⟪f x,bumpConv φ g x⟫_ℂ ∂volume := by
  let k := φ.normed (volume : Measure V)
  have hk : Continuous k := (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous
  obtain ⟨M,hM⟩ := hk.bounded_above_of_compact_support (φ.hasCompactSupport_normed (μ := (volume : Measure V)))
  let J : V × V → ℂ := fun z => k (z.1-z.2) • ⟪f z.2,g z.1⟫_ℂ
  have hJ : Integrable J ((volume : Measure V).prod volume) := by
    refine ((hg.norm.mul_prod hf.norm).const_mul |M|).mono' ?_ ?_
    · exact (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_snd.inner hg.aestronglyMeasurable.comp_fst)
    · exact ae_of_all _ fun z => by
        change ‖k (z.1-z.2) • ⟪f z.2,g z.1⟫_ℂ‖ ≤ |M| * (‖g z.1‖*‖f z.2‖)
        rw [norm_smul,mul_comm ‖g z.1‖]
        exact mul_le_mul ((hM _).trans (le_abs_self _)) (norm_inner_le_norm _ _) (norm_nonneg _) (abs_nonneg _)
  calc
    _ = ∫ x, ∫ y, J (x,y) ∂volume ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        have hi := bumpConv_integrable φ hf.locallyIntegrable x
        change ⟪bumpConv φ f x,g x⟫_ℂ = ∫ y, k (x-y) • ⟪f y,g x⟫_ℂ ∂volume
        rw [bumpConv,convolution_lsmul_swap]
        have he : ⟪∫ y, k (x-y) • f y ∂volume,g x⟫_ℂ =
            ∫ y, ⟪k (x-y) • f y,g x⟫_ℂ ∂volume := by
          rw [← inner_conj_symm,← integral_inner hi,← integral_conj]
          exact integral_congr_ae (ae_of_all _ fun y => inner_conj_symm _ _)
        rw [he]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change ⟪k (x-y) • f y,g x⟫_ℂ = k (x-y) • ⟪f y,g x⟫_ℂ
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (k (x-y)) (f y),inner_smul_left,RCLike.conj_ofReal,Complex.real_smul]
          rfl
    _ = ∫ y, ∫ x, J (x,y) ∂volume ∂volume := integral_integral_swap hJ
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have hi := bumpConv_integrable φ hg.locallyIntegrable y
        change ∫ x, k (x-y) • ⟪f y,g x⟫_ℂ ∂volume = ⟪f y,bumpConv φ g y⟫_ℂ
        rw [bumpConv,convolution_lsmul_swap,← integral_inner hi]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change k (x-y) • ⟪f y,g x⟫_ℂ = ⟪f y,k (y-x) • g x⟫_ℂ
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (k (y-x)) (g x),inner_smul_right,Complex.real_smul]
          have he : k (x-y) = k (y-x) := by
            rw [← neg_sub]
            exact φ.normed_neg _
          rw [he]
          rfl

end Bost.Lafforgue

module

public import Bost.Criterion.Gamma.JointAction
public import Bost.Criterion.Gamma.Compact

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty Pointwise

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

omit [SFinite μ] in
theorem continuous_act_lpOf (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous fun g : G => actCLM μ D g (columnIn μ D (lpOf μ D f hf hc)) := by
  apply continuous_iff_continuousAt.mpr
  intro g₀
  let F : G → G → B := fun g t => (modularScale g : ℂ) • D.alg.action g (f (t*g))
  have hF : Continuous fun z : G × G => F z.1 z.2 :=
    (Complex.continuous_ofReal.comp ((continuous_modularScale μ).comp continuous_fst)).smul
      ((continuous_action_uncurry D).comp
        (continuous_fst.prodMk (hf.comp (continuous_snd.mul continuous_fst))))
  obtain ⟨N, hN, hg₀⟩ := exists_compact_mem_nhds g₀
  let C := tsupport f * N⁻¹
  have hC : IsCompact C := hc.mul hN.inv
  have hsupp (g : G) (hg : g ∈ N) (t : G) (ht : t ∉ C) : F g t = 0 := by
    have h : f (t*g) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact ht ⟨t*g, hs, g⁻¹, inv_mem_inv.mpr hg, mul_inv_cancel_right t g⟩
    change (modularScale g : ℂ) • D.alg.action g (f (t*g)) = 0
    have hz : D.alg.action g (0:B) = 0 := map_zero (D.alg.action.toMonoidHom g)
    rw [h, hz, smul_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (Real.sqrt (μ.real C) + 1)
  have hδ : 0 < δ := by positivity
  have hnear : ∀ᶠ g in 𝓝 g₀, ∀ t ∈ C, ‖F g t - F g₀ t‖ < δ := by
    apply hC.eventually_forall_of_forall_eventually
    intro t _
    have h₁ : Continuous fun z : G × G => ‖F z.1 z.2 - F g₀ z.2‖ :=
      (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
    have h0 : ‖F g₀ t - F g₀ t‖ < δ := by rwa [sub_self, norm_zero]
    exact h₁.continuousAt.eventually_lt (x₀ := (g₀,t)) continuousAt_const h0
  have hmem : ∀ᶠ g in 𝓝 g₀, g ∈ N := hg₀
  filter_upwards [hnear, hmem] with g hg hgN
  rw [dist_eq_norm, actCLM_columnIn, actCLM_columnIn, ← map_sub]
  let ζ := translateValue μ D g (lpOf μ D f hf hc) - translateValue μ D g₀ (lpOf μ D f hf hc)
  have hae (k : G) : (translateValue μ D k (lpOf μ D f hf hc) : G → B) =ᵐ[μ] F k := by
    filter_upwards [translateValue_ae μ D k (lpOf μ D f hf hc),
      (quasiMeasurePreserving_right μ k).ae (lpOf_ae μ D f hf hc)] with t h₁ h₂
    rw [h₁, h₂]
  have hb : ∀ᵐ t ∂μ, ‖ζ t‖ ≤ C.indicator (fun _ => δ) t := by
    filter_upwards [hae g, hae g₀, Lp.coeFn_sub (translateValue μ D g (lpOf μ D f hf hc))
      (translateValue μ D g₀ (lpOf μ D f hf hc))] with t h₁ h₂ h₃
    rw [show ζ t = _ from h₃, Pi.sub_apply, h₁, h₂]
    by_cases ht : t ∈ C
    · rw [indicator_of_mem ht]
      exact (hg t ht).le
    · rw [indicator_of_notMem ht, hsupp g hgN t ht, hsupp g₀ (mem_of_mem_nhds hg₀) t ht, sub_self,
        norm_zero]
  refine ((norm_columnIn_le μ D ζ).trans (norm_lp_le_of_support μ D hC ζ hδ.le hb)).trans_lt ?_
  have h : δ * (Real.sqrt (μ.real C) + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith

end Bost.Criterion.Gamma.Regular

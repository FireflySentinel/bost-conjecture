module

public import Bost.LocallyCompact.HaarCrossedProduct

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact

variable {𝕜 G A T : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G}
  [IsMulLeftInvariant μ] [SFinite μ] [IsFiniteMeasureOnCompacts μ] [T2Space G]
  [TopologicalSpace T]

omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_ofIntegrable_family {f : T → G → A} (hf : Continuous fun z : T × G => f z.1 z.2)
    (hi : ∀ t, Integrable (f t) μ) {D : Set G} (hD : IsCompact D)
    (hz : ∀ t g, g ∉ D → f t g = 0) :
    Continuous fun t => HaarCrossedProduct.ofIntegrable (α := α) (f t) (hi t) := by
  let P (t : T) := HaarCrossedProduct.ofIntegrable (α := α) (f t) (hi t)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (μ.real D + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcont : Continuous fun z : T × G => dist (f z.1 z.2) (f t z.2) :=
    hf.dist (hf.comp (continuous_const.prodMk continuous_snd))
  have hnear : ∀ᶠ s in 𝓝 t, ∀ g ∈ D, dist (f s g) (f t g) < δ := by
    apply hD.eventually_forall_of_forall_eventually
    intro x _
    apply hcont.continuousAt.eventually_lt continuousAt_const
    simpa only [dist_self] using hδ
  filter_upwards [hnear] with s hs
  change dist (P s) (P t) < ε
  rw [dist_eq_norm, HaarCrossedProduct.norm_eq]
  have he : (fun g => ‖(P s - P t : HaarCrossedProduct α μ) g‖) =ᵐ[μ]
      fun g => ‖f s g - f t g‖ := by
    filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from P s) (show Lp A 1 μ from P t),
      HaarCrossedProduct.coe_ofIntegrable (α := α) (f s) (hi s),
      HaarCrossedProduct.coe_ofIntegrable (α := α) (f t) (hi t)] with g hab ha hb
    exact congrArg norm (hab.trans (congrArg₂ (· - ·) ha hb))
  rw [integral_congr_ae he]
  calc
    (∫ g, ‖f s g - f t g‖ ∂μ) ≤ ∫ g, D.indicator (fun _ => δ) g ∂μ := by
      apply integral_mono ((hi s).sub (hi t)).norm
        ((integrableOn_const (C := δ) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
          hD.isClosed.measurableSet)
      intro g
      change ‖f s g - f t g‖ ≤ D.indicator (fun _ => δ) g
      by_cases hg : g ∈ D
      · rw [indicator_of_mem hg]
        exact le_of_lt (by simpa only [dist_eq_norm] using hs g hg)
      · rw [indicator_of_notMem hg, hz s g hg, hz t g hg, sub_zero, norm_zero]
    _ = μ.real D * δ := by
      rw [integral_indicator_const _ hD.isClosed.measurableSet, smul_eq_mul]
    _ < ε := by
      dsimp [δ]
      have hd : 0 < 2 * (μ.real D + 1) := by positivity
      rw [mul_div, div_lt_iff₀ hd]
      nlinarith [measureReal_nonneg (μ := μ) (s := D)]

end Bost.LocallyCompact

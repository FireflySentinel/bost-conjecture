module

public import Bost.Criterion.Gamma.OrbitColumn
public import Bost.Criterion.Gamma.DenseColumns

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
theorem continuous_act (S : Space μ D) : Continuous fun g : G => actCLM μ D g S := by
  apply continuous_iff_continuousAt.mpr
  intro g₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, ⟨f, hf, hc, rfl⟩, hT⟩ :=
    Metric.mem_closure_iff.mp (dense_compactly_supported_columns μ D S) (ε/3) (by positivity)
  have h := Metric.tendsto_nhds.mp ((continuous_act_lpOf μ D f hf hc).tendsto g₀) (ε/3) (by positivity)
  filter_upwards [h] with g hg
  have hiso (k : G) (x y : Space μ D) : dist (actCLM μ D k x) (actCLM μ D k y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_actCLM]
  refine (dist_triangle4 _ (actCLM μ D g (columnIn μ D (lpOf μ D f hf hc)))
    (actCLM μ D g₀ (columnIn μ D (lpOf μ D f hf hc))) _).trans_lt ?_
  rw [hiso, hiso, dist_comm (columnIn μ D (lpOf μ D f hf hc)) S]
  linarith

instance equivariant_stronglyContinuous : (equivariant μ D).StronglyContinuous :=
  ⟨continuous_act μ D⟩

end Bost.Criterion.Gamma.Regular

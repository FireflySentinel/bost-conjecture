module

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

omit [μ.InnerRegular] [SFinite μ] in
theorem dense_compactly_supported_columns :
    Dense {S : Space μ D | ∃ (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f),
      columnIn μ D (lpOf μ D f hf hc) = S} := by
  have h : Dense {ζ : L2 | ∃ (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f),
      lpOf μ D f hf hc = ζ} := by
    intro ζ
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g, hgc, hg, hgcont, hgm⟩ := (Lp.memLp ζ).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2:ℝ≥0∞) ≠ ∞) (ε := ENNReal.ofReal (ε/2))
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨lpOf μ D g hgcont hgc, ⟨g, hgcont, hgc, rfl⟩, ?_⟩
    have he : dist ζ (lpOf μ D g hgcont hgc) ≤ ε/2 := by
      rw [Lp.dist_def]
      refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hg
      filter_upwards [lpOf_ae μ D g hgcont hgc] with t ht
      rw [Pi.sub_apply, Pi.sub_apply, ht]
    linarith
  have h₁ := (denseRange_columnIn μ D).dense_image (columnIn μ D).continuous h
  refine h₁.mono ?_
  rintro _ ⟨ζ, ⟨f, hf, hc, rfl⟩, rfl⟩
  exact ⟨f, hf, hc, rfl⟩

end Bost.Criterion.Gamma.Regular

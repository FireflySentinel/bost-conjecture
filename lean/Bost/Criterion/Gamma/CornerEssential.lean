module

public import Bost.Criterion.Gamma.CornerCentralColumn
public import Bost.Criterion.Gamma.CutoffIsometry
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ZeroAtInfty ENNReal

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v w z

theorem dense_hasCompactSupport_zeroAtInfty {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] : Dense {h : C₀(Y,ℂ) | HasCompactSupport h} := by
  refine fun f => Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hK : IsCompact {y : Y | ε / 2 ≤ ‖f y‖} := by
    have h : {y : Y | ‖f y‖ < ε / 2} ∈ cocompact Y :=
      (tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty').eventually
        (gt_mem_nhds (half_pos hε))
    obtain ⟨C, hC, hs⟩ := mem_cocompact.mp h
    refine hC.of_isClosed_subset (isClosed_le continuous_const (map_continuous f).norm)
      fun y hy => ?_
    by_contra hy'
    have h' : ‖f y‖ < ε / 2 := hs hy'
    exact absurd h' (not_lt.mpr hy)
  obtain ⟨φ, h₁, -, hc, hφ⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty _)
  let g : C₀(Y,ℂ) := ⟨⟨fun y => (φ y : ℂ) * f y,
    (Complex.continuous_ofReal.comp φ.continuous).mul (map_continuous f)⟩, by
    refine HasCompactSupport.is_zero_at_infty (HasCompactSupport.mul_right ?_)
    exact hc.comp_left Complex.ofReal_zero⟩
  have hg : HasCompactSupport g :=
    HasCompactSupport.mul_right (f' := fun y => f y) (hc.comp_left Complex.ofReal_zero)
  refine ⟨g, hg, ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_
  change ‖f y - (φ y : ℂ) * f y‖ ≤ ε / 2
  by_cases hy : ε / 2 ≤ ‖f y‖
  · rw [h₁ hy, Pi.one_apply, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact (half_pos hε).le
  · have h : f y - (φ y : ℂ) * f y = ((1 - φ y : ℝ) : ℂ) * f y := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hφ y).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hφ y).1)).trans
      (le_of_not_ge hy)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

theorem cutoff_adjoint_apply_central {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
    (c : Cutoff μ Y) {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (θ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (h : C₀(Y,ℂ)) (ζ : K) :
    adjoint (cutoffIsometry c θ) (cutoffIsometry c θ (θ h ζ)) = θ h ζ := by
  have hθ : Continuous fun h : C₀(Y,ℂ) => θ h ζ :=
    (ContinuousLinearMap.apply ℂ K ζ).continuous.comp (representationCLM θ).continuous
  exact isClosed_property
    (e := fun a : {h : C₀(Y,ℂ) | HasCompactSupport h} => (a : C₀(Y,ℂ)))
    dense_hasCompactSupport_zeroAtInfty.denseRange_val
    (isClosed_eq ((adjoint (cutoffIsometry c θ)).continuous.comp
      ((cutoffIsometry c θ).continuous.comp hθ)) hθ)
    (fun a => adjoint_cutoffIsometry_apply_essential c θ a.1 a.2 ζ) h

end Bost.Criterion.Gamma

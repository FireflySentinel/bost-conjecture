module

public import Bost.Criterion.Gamma.Compact
public import Bost.Criterion.Gamma.ColumnRep

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [InnerRegular μ] [SFinite μ] in
theorem continuous_lp_family {X : Type w} [TopologicalSpace X] (F : X → G → D.alg.carrier)
    (hF : Continuous fun z : X × G => F z.1 z.2) (z : X → Lp D.alg.carrier 2 μ)
    (hz : ∀ x, (z x : G → D.alg.carrier) =ᵐ[μ] F x)
    (hK : ∀ x₀, ∃ N ∈ 𝓝 x₀, ∃ C : Set G, IsCompact C ∧ ∀ x ∈ N, ∀ t ∉ C, F x t = 0) :
    Continuous z := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN, C, hC, h⟩ := hK x₀
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : X → C(C, D.alg.carrier) := fun x => ⟨fun t => F x t,
    hF.comp ((continuous_const (y := x)).prodMk continuous_subtype_val)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  let δ := ε / (Real.sqrt (μ.real C) + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hN, Metric.tendsto_nhds.mp (hf.tendsto x₀) δ hδ] with x hx hd
  have hb : ∀ᵐ t ∂μ, ‖(z x - z x₀ : Lp D.alg.carrier 2 μ) t‖ ≤ C.indicator (fun _ => δ) t := by
    filter_upwards [Lp.coeFn_sub (z x) (z x₀), hz x, hz x₀] with t h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
    by_cases ht : t ∈ C
    · rw [indicator_of_mem ht, ← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist (f := f x) (g := f x₀) ⟨t, ht⟩).trans hd.le
    · rw [indicator_of_notMem ht, h x hx t ht, h x₀ (mem_of_mem_nhds hN) t ht, sub_self, norm_zero]
  rw [dist_eq_norm]
  refine (Regular.norm_lp_le_of_support μ D hC _ hδ.le hb).trans_lt ?_
  have h' : δ * (Real.sqrt (μ.real C) + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [Real.sqrt_nonneg (μ.real C)]

def columnBilin : essentialHilbert D →L[ℂ]
    Lp D.alg.carrier 2 μ →L[ℂ] Lp (essentialHilbert D) 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun η ζ => columnValue μ D η ζ)
      (fun η η' ζ => by
        refine Lp.ext ?_
        filter_upwards [columnValue_ae μ D (η + η') ζ, columnValue_ae μ D η ζ,
          columnValue_ae μ D η' ζ, Lp.coeFn_add (columnValue μ D η ζ) (columnValue μ D η' ζ)]
          with t h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add])
      (fun c η ζ => by
        refine Lp.ext ?_
        filter_upwards [columnValue_ae μ D (c • η) ζ, columnValue_ae μ D η ζ,
          Lp.coeFn_smul c (columnValue μ D η ζ)] with t h₁ h₂ h₃
        rw [h₁, h₃, Pi.smul_apply, h₂, map_smul])
      (fun η ζ ζ' => map_add _ _ _) (fun c η ζ => map_smul _ _ _))
    1 fun η ζ => by
      change ‖columnValue μ D η ζ‖ ≤ 1 * ‖η‖ * ‖ζ‖
      rw [one_mul]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [columnValue_ae μ D η ζ] with t ht
      rw [ht]
      exact ((essentialCoefficient D (ζ t)).le_opNorm η).trans
        ((mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)
          (ζ t)) (norm_nonneg η)).trans_eq (mul_comm _ _))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem columnBilin_apply (η : essentialHilbert D) (ζ : Lp D.alg.carrier 2 μ) :
    columnBilin μ D η ζ = columnValue μ D η ζ := rfl

end Bost.Criterion.Gamma

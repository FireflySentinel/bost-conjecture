module

public import Bost.Criterion.Gamma.CompactDense
public import Bost.Criterion.Gamma.CornerCentralColumn
public import Bost.Criterion.Gamma.CutoffIsometry
public import Bost.Criterion.Gamma.DescentEssential

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct ZeroAtInfty MultiplierAlgebra
  CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "H" => essentialHilbert D

local notation "K₀" => cornerHilbert μ D

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem cornerFirst_mem_essential (y : Lp H 2 μ) :
    cornerFirst μ D y ∈
      (Submodule.span ℂ {z : K₀ | ∃ f w, cornerCentral μ D θ f w = z}).topologicalClosure := by
  let N : Submodule ℂ K₀ :=
    (Submodule.span ℂ {z : K₀ | ∃ f w, cornerCentral μ D θ f w = z}).topologicalClosure
  have hN : IsClosed (N : Set K₀) := Submodule.isClosed_topologicalClosure _
  change cornerFirst μ D y ∈ N
  have h₁ (η : H) (ζ : Lp D.alg.carrier 2 μ) : cornerFirst μ D (columnValue μ D η ζ) ∈ N := by
    refine Regular.lp_two_induction μ
      (fun ζ => cornerFirst μ D (columnValue μ D η ζ) ∈ N)
      (hN.preimage ((cornerFirst μ D).comp (columnValue μ D η)).continuous)
      (fun a b ha hb => by
        rw [map_add, map_add]
        exact N.add_mem ha hb) (fun s hs hμs d => ?_) ζ
    let L : D.alg.carrier →L[ℂ] K₀ :=
      (cornerFirst μ D).comp ((columnValue μ D η).comp (Regular.indicatorCLM μ hs hμs))
    have hle : Submodule.span ℂ {x : D.alg.carrier | ∃ f d, (θ.hom f).fst d = x} ≤
        N.comap L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, e, rfl⟩
      have he : Regular.indicatorCLM μ hs hμs ((θ.hom f).fst e) =
          Regular.multiply μ D (θ.hom f) (Regular.indicatorCLM μ hs hμs e) := by
        refine Lp.ext ?_
        filter_upwards [Regular.indicatorCLM_ae μ hs hμs ((θ.hom f).fst e),
          Regular.multiply_ae μ D (θ.hom f) (Regular.indicatorCLM μ hs hμs e),
          Regular.indicatorCLM_ae μ hs hμs e] with t h₁ h₂ h₃
        rw [h₁, h₂, h₃]
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht, indicator_of_mem ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero]
      change cornerFirst μ D (columnValue μ D η
        (Regular.indicatorCLM μ hs hμs ((θ.hom f).fst e))) ∈ N
      rw [he, ← cornerCentral_column]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, _, rfl⟩)
    exact closure_minimal (SetLike.coe_subset_coe.mpr hle) (hN.preimage L.continuous)
      (θ.nondegenerate d)
  refine (denseRange_firstSource μ D).induction_on (p := fun y => cornerFirst μ D y ∈ N) y
    (hN.preimage (cornerFirst μ D).continuous) fun a => ?_
  induction a using TensorProduct.inductionOn with
  | tmul ζ η => exact h₁ η ζ
  | add a b ha hb =>
    rw [map_add, map_add]
    exact N.add_mem ha hb

omit [SecondCountableTopology Y] in
theorem adjoint_cutoffIsometry_essential {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (c : Cutoff μ Y) {z : K}
    (hz : z ∈ (Submodule.span ℂ {z : K | ∃ f w, π f w = z}).topologicalClosure) :
    adjoint (cutoffIsometry c π) (cutoffIsometry c π z) = z := by
  let V := cutoffIsometry c π
  let S : Submodule ℂ K := LinearMap.eqLocus ((adjoint V).comp V).toLinearMap LinearMap.id
  have hS : IsClosed (S : Set K) := isClosed_eq ((adjoint V).comp V).continuous continuous_id
  have hle : Submodule.span ℂ {z : K | ∃ f w, π f w = z} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, w, rfl⟩
    have hπ : Continuous fun g : C₀(Y,ℂ) => π g w :=
      (ContinuousLinearMap.apply ℂ K w).continuous.comp (representationCLM π).continuous
    refine closure_minimal (s := {g : C₀(Y,ℂ) | HasCompactSupport g})
      (t := (fun g => π g w) ⁻¹' (S : Set K)) (fun g hg => ?_)
      (hS.preimage hπ) (Regular.compactlySupported_dense_c0 f)
    exact adjoint_cutoffIsometry_apply_essential c π g hg w
  exact Submodule.topologicalClosure_minimal _ hle hS hz

theorem adjoint_cutoffIsometry_cornerFirst (c : Cutoff μ Y) (y : Lp H 2 μ) :
    adjoint (cutoffIsometry c (cornerCentral μ D θ))
        (cutoffIsometry c (cornerCentral μ D θ) (cornerFirst μ D y)) = cornerFirst μ D y :=
  adjoint_cutoffIsometry_essential μ (cornerCentral μ D θ) c (cornerFirst_mem_essential μ D θ y)

end Bost.Criterion.Gamma

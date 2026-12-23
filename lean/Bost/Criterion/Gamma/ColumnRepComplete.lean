module

public import Bost.Criterion.Gamma.ColumnRepOrtho

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "M" => Regular.coeffModule μ D

local notation "K₀" => ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem isometry_complete (w : K₀) :
    firstIsometry μ D (adjoint (firstIsometry μ D) w) +
      secondIsometry μ D (adjoint (secondIsometry μ D) w) = w := by
  let P : K₀ →L[ℂ] K₀ := (firstIsometry μ D).comp (adjoint (firstIsometry μ D)) +
    (secondIsometry μ D).comp (adjoint (secondIsometry μ D))
  have hfirst (y : Lp H 2 μ) : P (firstIsometry μ D y) = firstIsometry μ D y := by
    change firstIsometry μ D (adjoint (firstIsometry μ D) (firstIsometry μ D y)) +
      secondIsometry μ D (adjoint (secondIsometry μ D) (firstIsometry μ D y)) = _
    rw [adjoint_first_isometry, adjoint_second_first, map_zero, add_zero]
  have hsecond (z : H) : P (secondIsometry μ D z) = secondIsometry μ D z := by
    change firstIsometry μ D (adjoint (firstIsometry μ D) (secondIsometry μ D z)) +
      secondIsometry μ D (adjoint (secondIsometry μ D) (secondIsometry μ D z)) = _
    rw [adjoint_second_isometry, adjoint_first_second, map_zero, zero_add]
  have h : P = ContinuousLinearMap.id ℂ K₀ := by
    refine ContinuousLinearMap.ext_on (ModuleRep.dense_span_tmul M H ρ) ?_
    rintro _ ⟨x, η, rfl⟩
    change P (ModuleRep.tmul M H ρ x η) = ModuleRep.tmul M H ρ x η
    have h₁ : P (ModuleRep.tmul M H ρ (ModuleRep.first M x.1) η) =
        ModuleRep.tmul M H ρ (ModuleRep.first M x.1) η := by
      refine Regular.columnIn_ext μ D
        (f := fun y : Regular.Space μ D => P (ModuleRep.tmul M H ρ (ModuleRep.first M y) η))
        (g := fun y : Regular.Space μ D => ModuleRep.tmul M H ρ (ModuleRep.first M y) η)
        (P.continuous.comp (continuous_tmul_first μ D η)) (continuous_tmul_first μ D η)
        (fun ζ => ?_) x.1
      change P (ModuleRep.tmul M H ρ (ModuleRep.first M (moduleColumn μ D ζ)) η) =
          ModuleRep.tmul M H ρ (ModuleRep.first M (moduleColumn μ D ζ)) η
      rw [← firstIsometry_value, hfirst]
    have h₂ : P (ModuleRep.tmul M H ρ (ModuleRep.second M x.2) η) =
        ModuleRep.tmul M H ρ (ModuleRep.second M x.2) η := by
      rw [← secondIsometry_value, hsecond]
    have hx : ModuleRep.tmul M H ρ x η = ModuleRep.tmul M H ρ (ModuleRep.first M x.1) η +
        ModuleRep.tmul M H ρ (ModuleRep.second M x.2) η := by
      rw [← LinearMap.add_apply, ← map_add, ModuleRep.first_add_second]
    rw [hx, map_add, h₁, h₂]
  exact DFunLike.congr_fun h w

end Bost.Criterion.Gamma

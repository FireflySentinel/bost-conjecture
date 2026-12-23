module

public import Bost.Criterion.Gamma.ColumnRep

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

def secondSource : B ⊗[ℂ] H →ₗ[ℂ] H :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun d η => ρ d η)
    (fun d d' η => by rw [map_add, _root_.add_apply])
    (fun c d η => by rw [map_smul, _root_.smul_apply])
    (fun d η η' => map_add _ _ _) (fun c d η => map_smul _ _ _))

def secondTarget : B ⊗[ℂ] H →ₗ[ℂ] K₀ :=
  TensorProduct.lift ((ModuleRep.tmul M H ρ).comp (ModuleRep.second M))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem secondSource_tmul (d : B) (η : H) : secondSource D (d ⊗ₜ η) = ρ d η := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem secondTarget_tmul (d : B) (η : H) :
    secondTarget μ D (d ⊗ₜ η) = ModuleRep.tmul M H ρ (ModuleRep.second M d) η := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem inner_secondTarget (a b : B ⊗[ℂ] H) :
    ⟪secondTarget μ D a, secondTarget μ D b⟫_ℂ = ⟪secondSource D a, secondSource D b⟫_ℂ := by
  induction a using TensorProduct.inductionOn with
  | tmul d η =>
    induction b using TensorProduct.inductionOn with
    | tmul d' η' =>
      rw [secondTarget_tmul, secondTarget_tmul, secondSource_tmul, secondSource_tmul,
        ModuleRep.inner_tmul, ModuleRep.inner_second, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, adjoint_inner_right]
    | add x y hx hy => rw [map_add, map_add, inner_add_right, inner_add_right, hx, hy]
  | add x y hx hy => rw [map_add, map_add, inner_add_left, inner_add_left, hx, hy]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem norm_secondTarget (a : B ⊗[ℂ] H) : ‖secondTarget μ D a‖ = ‖secondSource D a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_secondTarget]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem denseRange_secondSource : DenseRange (secondSource D) := by
  have h : (Submodule.span ℂ {x | ∃ d h, ρ d h = x} : Set H) ⊆
      (LinearMap.range (secondSource D) : Set H) := by
    change Submodule.span ℂ {x | ∃ d h, ρ d h = x} ≤ LinearMap.range (secondSource D)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, η, rfl⟩
    exact ⟨d ⊗ₜ η, rfl⟩
  exact (essentialCoefficient_dense D).mono h

def secondIsometry : H →L[ℂ] K₀ := (secondTarget μ D).extendOfNorm (secondSource D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem secondIsometry_source (a : B ⊗[ℂ] H) :
    secondIsometry μ D (secondSource D a) = secondTarget μ D a :=
  LinearMap.extendOfNorm_eq (denseRange_secondSource D)
    ⟨1, fun x => (norm_secondTarget μ D x).le.trans (one_mul _).ge⟩ a

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem secondIsometry_value (d : B) (η : H) :
    secondIsometry μ D (ρ d η) = ModuleRep.tmul M H ρ (ModuleRep.second M d) η :=
  secondIsometry_source μ D (d ⊗ₜ η)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem norm_secondIsometry (z : H) : ‖secondIsometry μ D z‖ = ‖z‖ := by
  refine (denseRange_secondSource D).induction_on
    (p := fun z => ‖secondIsometry μ D z‖ = ‖z‖) z
    (isClosed_eq (secondIsometry μ D).continuous.norm continuous_norm) fun a => ?_
  rw [secondIsometry_source, norm_secondTarget]

end Bost.Criterion.Gamma

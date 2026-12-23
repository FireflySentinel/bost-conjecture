module

public import Bost.KK.InductionTensorCoefficientScale

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac Bost.Criterion.Haar
open OAI.WeakPureInfiniteness Set Filter Topology TopologicalSpace
open MeasureTheory
open scoped BoundedContinuousFunction

namespace Bost.KK.External

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G)
  {P D : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra D]
  {R : Type w} [NonUnitalCStarAlgebra R] (γ : IsometricAction ℂ K R) [γ.PreservesStar]

attribute [local instance] inducedCoefficientCStar
attribute [local irreducible] spatialAmbientCStar

omit [IsTopologicalGroup G] in
theorem scale_mem_range_of_elementary (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (T0 : MinimalTensor P D →⋆ₙₐ[ℂ] Induced K γ) (F : D → D)
    (h : ∀ a f, sectionScale K γ φ hφ (T0 (minimalElementary a f)) = T0 (minimalElementary a (F f)))
    (z : MinimalTensor P D) :
    sectionScale K γ φ hφ (T0 z) ∈ Set.range T0 := by
  let E : Induced K γ →L[ℂ] Induced K γ := sectionScale K γ φ hφ
  let t : MinimalTensor P D →ₗ[ℂ] Induced K γ := (T0 : MinimalTensor P D →ₗ[ℂ] Induced K γ)
  let N : Submodule ℂ (Induced K γ) := LinearMap.range t
  let L : MinimalTensor P D →ₗ[ℂ] Induced K γ := (E : Induced K γ →ₗ[ℂ] Induced K γ).comp t
  have hc : IsClosed (L ⁻¹' Set.range T0) :=
    (nonUnitalStarHom_isClosed_range T0).preimage (E.continuous.comp (nonUnitalStarHom_continuous T0))
  have hs : Submodule.span ℂ (Set.range fun p : P × D => minimalElementary p.1 p.2) ≤ N.comap L := by
    rw [Submodule.span_le]
    rintro w ⟨⟨a,f⟩,rfl⟩
    exact ⟨_, (h a f).symm⟩
  exact closure_minimal hs hc (dense_minimalElementary z)

end Bost.KK.External

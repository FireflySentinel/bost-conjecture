module

public import Bost.Criterion.Haar.GreenTransferRange

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance transferSurjCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferSurjLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {B : Obj.{max u v} ℂ L} {K H : Type (max u v)}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : B.alg.carrier →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (V : K →L[ℂ] H) (hV : ∀ d, V.comp (τ d) = (π d).comp V)
  (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H)

omit hL in
theorem baseBlock_mem_compressionRange (hτ : Injective τ) (hπ : Injective π)
    (a : baseAlgebra L ν B.alg.action π) :
    baseBlock.{u,v} μ L ν a.val ∈ compressionRange.{u,v} μ L ν B τ π V hV hV₁ := by
  have hc : Continuous (baseBlock.{u,v} μ L ν (H := H)) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  refine closure_minimal (s := range (baseIntegrated L ν B.alg.action π))
    (t := baseBlock.{u,v} μ L ν ⁻¹' (compressionRange.{u,v} μ L ν B τ π V hV hV₁ : Set _)) ?_
    ((isClosed_compressionRange.{u,v} μ L ν τ π V hV hV₁ hτ hπ).preimage hc) a.property
  rintro _ ⟨g, rfl⟩
  exact ⟨_, compressionSubHom_base.{u,v} μ L ν τ π V hV hV₁ g
    (base_block_mem μ L ν B.alg.action τ _ (baseIntegrated_mem L ν B.alg.action τ g))⟩

omit hL in
theorem vectorBlock_mem_compressionRange (hτ : Injective τ) (hπ : Injective π)
    (x : vectorSpace μ L ν B.alg.action π) :
    (rightInclusion (Lp H 2 ν) (Lp H 2 μ)).comp
        (x.val.comp (leftProjection (Lp H 2 ν) (Lp H 2 μ))) ∈
      compressionRange.{u,v} μ L ν B τ π V hV hV₁ := by
  let T : (Lp H 2 ν →L[ℂ] Lp H 2 μ) →ₗ[ℂ]
      (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) :=
    { toFun := fun y => (rightInclusion (Lp H 2 ν) (Lp H 2 μ)).comp
        (y.comp (leftProjection (Lp H 2 ν) (Lp H 2 μ)))
      map_add' := fun a b => by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun r a => by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply] }
  have hc : Continuous T :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h : vectorSpace μ L ν B.alg.action π ≤ (compressionRange.{u,v} μ L ν B τ π V hV hV₁).comap T := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isClosed_compressionRange.{u,v} μ L ν τ π V hV hV₁ hτ hπ).preimage hc)
    rintro _ ⟨ξ, rfl⟩
    exact compressionSubHom_vector.{u,v} μ L ν τ π V hV hV₁ ξ
  exact h x.property

omit hL in
theorem compressionSubHom_surjective (hτ : Injective τ) (hπ : Injective π) :
    Surjective (compressionSubHom.{u,v} μ L ν τ π V hV hV₁) := by
  intro z
  set M := compressionRange.{u,v} μ L ν B τ π V hV hV₁ with hM
  have hcol : ∀ c ∈ baseColumns μ L ν B.alg.action π, c.val ∈ M := by
    rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact baseBlock_mem_compressionRange.{u,v} μ L ν τ π V hV hV₁ hτ hπ a
    · exact vectorBlock_mem_compressionRange.{u,v} μ L ν τ π V hV hV₁ hτ hπ x
  have h : columnSpan μ L ν B.alg.action π (baseColumns μ L ν B.alg.action π) ≤ M := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_compressionRange.{u,v} μ L ν τ π V hV hV₁ hτ hπ)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_star_mem_compressionRange.{u,v} μ L ν τ π V hV hV₁ (hcol a ha) (hcol b hb)
  obtain ⟨w, hw⟩ := h (linking_mem_baseColumnSpan μ L ν B.alg.action π ⟨z.val, z.mem⟩)
  exact ⟨w, ClosedSub.ext hw⟩

end Bost.Criterion.Haar.Green

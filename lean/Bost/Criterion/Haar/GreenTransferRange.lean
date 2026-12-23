module

public import Bost.Criterion.Haar.GreenTransferSub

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

local instance transferRangeCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferRangeLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {B : Obj.{max u v} ℂ L} {K H : Type (max u v)}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : B.alg.carrier →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (V : K →L[ℂ] H) (hV : ∀ d, V.comp (τ d) = (π d).comp V)
  (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H)

def compressionRange (B : Obj.{max u v} ℂ L) {K H : Type (max u v)}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (τ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : B.alg.carrier →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (V : K →L[ℂ] H) (hV : ∀ d, V.comp (τ d) = (π d).comp V)
    (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H) :
    Submodule ℂ (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) where
  carrier := range fun w => (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ w).val
  zero_mem' := ⟨0, congrArg ClosedSub.val (map_zero (compressionSubHom.{u,v} μ L ν τ π V hV hV₁))⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, (congrArg ClosedSub.val
    (map_add (compressionSubHom.{u,v} μ L ν τ π V hV hV₁) x y)).trans (congrArg₂ (· + ·) hx hy)⟩
  smul_mem' := fun r _ ⟨x, hx⟩ => ⟨r • x, (congrArg ClosedSub.val
    (map_smul (compressionSubHom.{u,v} μ L ν τ π V hV hV₁) r x)).trans (congrArg (r • ·) hx)⟩

omit hL in
theorem isClosed_compressionRange (hτ : Injective τ) (hπ : Injective π) :
    IsClosed (compressionRange.{u,v} μ L ν B τ π V hV hV₁ : Set
      (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))) := by
  have h : Isometry fun w => (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ w).val := by
    refine AddMonoidHomClass.isometry_of_norm
      ((ClosedSub.valLinear.comp (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ :
        LinkingSub.{u,v} μ L ν B.alg.action τ →ₗ[ℂ] LinkingSub.{u,v} μ L ν B.alg.action π))) fun w => ?_
    exact NonUnitalStarAlgHom.norm_map (compressionSubHom.{u,v} μ L ν τ π V hV hV₁)
      (compressionSubHom_injective.{u,v} μ L ν τ π V hV hV₁ hτ hπ) w
  exact h.isClosedEmbedding.isClosed_range

omit hL in
theorem mul_star_mem_compressionRange {s t : LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)}
    (hs : s ∈ compressionRange.{u,v} μ L ν B τ π V hV hV₁)
    (ht : t ∈ compressionRange.{u,v} μ L ν B τ π V hV hV₁) :
    s * star t ∈ compressionRange.{u,v} μ L ν B τ π V hV hV₁ := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  refine ⟨x * star y, ?_⟩
  have h : compressionSubHom.{u,v} μ L ν τ π V hV hV₁ (x * star y) =
      compressionSubHom.{u,v} μ L ν τ π V hV hV₁ x *
        star (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ y) := by
    rw [map_mul, map_star]
  exact (congrArg ClosedSub.val h).trans (congrArg₂ (fun a b => a * star b) hx hy)

end Bost.Criterion.Haar.Green

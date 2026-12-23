module

public import Bost.Criterion.Haar.GreenTransferOperator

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

section ClosedSubHom

universe w

variable {K K' : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {S : NonUnitalStarSubalgebra ℂ (K →L[ℂ] K)} {hS : IsClosed (S : Set (K →L[ℂ] K))}
  {S' : NonUnitalStarSubalgebra ℂ (K' →L[ℂ] K')} {hS' : IsClosed (S' : Set (K' →L[ℂ] K'))}

def closedSubHom (g : (K →L[ℂ] K) → (K' →L[ℂ] K')) (hg : ∀ a ∈ S, g a ∈ S') (hadd : ∀ a b, g (a + b) = g a + g b)
    (hsmul : ∀ (c : ℂ) a, g (c • a) = c • g a)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, g (a * b) = g a * g b) (hstar : ∀ a, g (star a) = star (g a)) :
    ClosedSub S hS →⋆ₙₐ[ℂ] ClosedSub S' hS' where
  toFun a := ClosedSub.mk (g a.val) (hg _ a.mem)
  map_smul' c a := ClosedSub.ext (hsmul c a.val)
  map_zero' := ClosedSub.ext (by
    change g 0 = 0
    have h := hsmul 0 0
    rwa [zero_smul, zero_smul] at h)
  map_add' a b := ClosedSub.ext (hadd a.val b.val)
  map_mul' a b := ClosedSub.ext (hmul a.val a.mem b.val b.mem)
  map_star' a := ClosedSub.ext (hstar a.val)

end ClosedSubHom

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance transferSubCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferSubLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {B : Obj.{max u v} ℂ L} {K H : Type (max u v)}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : B.alg.carrier →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (V : K →L[ℂ] H) (hV : ∀ d, V.comp (τ d) = (π d).comp V)
  (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H)

def compressionSubHom :
    LinkingSub.{u,v} μ L ν B.alg.action τ →⋆ₙₐ[ℂ] LinkingSub.{u,v} μ L ν B.alg.action π :=
  closedSubHom (S := linkingAlgebra μ L ν B.alg.action τ)
    (hS := isClosed_linkingAlgebra μ L ν B.alg.action τ)
    (S' := linkingAlgebra μ L ν B.alg.action π)
    (hS' := isClosed_linkingAlgebra μ L ν B.alg.action π)
    (compressionOperator.{u,v} μ L ν V)
    (compressionOperator_mem.{u,v} μ L ν τ π V hV hV₁)
    (compressionOperator_add.{u,v} μ L ν V) (compressionOperator_smul.{u,v} μ L ν V)
    (compressionOperator_mul.{u,v} μ L ν τ π V hV hV₁)
    (compressionOperator_star.{u,v} μ L ν V)

omit hL in
theorem compressionSubHom_injective (hτ : Injective τ) (hπ : Injective π) :
    Injective (compressionSubHom.{u,v} μ L ν τ π V hV hV₁) := by
  intro z w h
  have h' : compressionHom μ L ν B.alg.action τ π V hV hV₁ ⟨z.val, z.mem⟩ =
      compressionHom μ L ν B.alg.action τ π V hV hV₁ ⟨w.val, w.mem⟩ := by
    refine Subtype.ext ?_
    rw [compressionHom_val, compressionHom_val]
    exact congrArg ClosedSub.val h
  exact ClosedSub.ext (congrArg Subtype.val
    (compressionHom_injective μ L ν B.alg.action τ π V hV hV₁ hτ hπ h'))

omit hL in
theorem compressionSubHom_val (z : LinkingSub.{u,v} μ L ν B.alg.action τ) :
    (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ z).val = compressionOperator.{u,v} μ L ν V z.val := rfl

omit hL in
theorem compressionSubHom_base (g : HaarCrossedProduct B.alg.action ν)
    (h : baseBlock.{u,v} μ L ν (baseIntegrated L ν B.alg.action τ g) ∈
      linkingAlgebra μ L ν B.alg.action τ) :
    (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ (ClosedSub.mk _ h)).val =
      baseBlock.{u,v} μ L ν (baseIntegrated L ν B.alg.action π g) := by
  rw [compressionSubHom_val, ClosedSub.val_mk, compressionOperator_baseBlock.{u,v},
    compression_base_integrated.{u,v} L ν τ π V hV hV₁ g]

omit hL in
theorem compressionSubHom_induced (g : HaarCrossedProduct (inducedAction L B.alg.action) μ)
    (h : inducedBlock.{u,v} μ L ν (inducedIntegrated μ L B.alg.action τ g) ∈
      linkingAlgebra μ L ν B.alg.action τ) :
    (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ (ClosedSub.mk _ h)).val =
      inducedBlock.{u,v} μ L ν (inducedIntegrated μ L B.alg.action π g) := by
  rw [compressionSubHom_val, ClosedSub.val_mk, compressionOperator_inducedBlock.{u,v},
    compression_induced_integrated.{u,v} μ L τ π V hV hV₁ g]

include hV in
omit hL in
theorem compressionSubHom_vector (ξ : C_c(G, B.alg.carrier)) :
    ∃ w : LinkingSub.{u,v} μ L ν B.alg.action τ, (compressionSubHom.{u,v} μ L ν τ π V hV hV₁ w).val =
      (rightInclusion (Lp H 2 ν) (Lp H 2 μ)).comp
        ((creation μ L ν B.alg.action π ξ).comp (leftProjection (Lp H 2 ν) (Lp H 2 μ))) := by
  have hm := vector_block_mem μ L ν B.alg.action τ _ (creation_mem μ L ν B.alg.action τ ξ)
  refine ⟨ClosedSub.mk _ hm, ?_⟩
  have h₂ : (V.compLpL 2 μ).comp ((creation μ L ν B.alg.action τ ξ).comp
      ((adjoint V).compLpL 2 ν)) = creation μ L ν B.alg.action π ξ := by
    rw [← ContinuousLinearMap.comp_assoc,
      creation_intertwine μ L ν B.alg.action τ π V hV, ContinuousLinearMap.comp_assoc,
      compLpL_comp_eq_id ν V (adjoint V) hV₁, ContinuousLinearMap.comp_id]
  rw [compressionSubHom_val, ClosedSub.val_mk, compressionOperator_vectorBlock.{u,v}, h₂]

end Bost.Criterion.Haar.Green

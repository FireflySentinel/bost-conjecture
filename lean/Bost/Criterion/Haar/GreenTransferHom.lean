module

public import Bost.Criterion.Haar.GreenTransferSurj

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

theorem exists_starHom_of_bijective {A A' C D : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
    (φ : A →⋆ₙₐ[ℂ] A') (hφ : Bijective φ) (χ : A →⋆ₙₐ[ℂ] C) (κ : C →⋆ₙₐ[ℂ] D) :
    ∃ ψ : A' →⋆ₙₐ[ℂ] D, ∀ a b, φ a = b → ψ b = κ (χ a) := by
  let e := StarAlgEquiv.ofBijective φ hφ
  let ψ : A' →⋆ₙₐ[ℂ] A :=
    { toFun := e.symm
      map_smul' := fun r a => map_smul e.symm r a
      map_zero' := map_zero e.symm
      map_add' := map_add e.symm
      map_mul' := map_mul e.symm
      map_star' := map_star e.symm }
  refine ⟨κ.comp (χ.comp ψ), fun a b h => ?_⟩
  subst h
  change κ (χ (e.symm (e a))) = κ (χ a)
  rw [e.symm_apply_apply]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance transferHomCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferHomLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B')

local notation "π" => faithfulCoefficientRepresentation B.alg.carrier
local notation "π'" => faithfulCoefficientRepresentation B'.alg.carrier

def linkingSubInclusion :
    LinkingSub μ L ν B.alg.action ((π').comp f.toHom) →⋆ₙₐ[ℂ]
      LinkingSub μ L ν B'.alg.action π' where
  toFun z := ClosedSub.mk z.val (linkingAlgebra_comp_le.{u,v} μ L ν f z.mem)
  map_smul' _ _ := ClosedSub.ext rfl
  map_zero' := ClosedSub.ext rfl
  map_add' _ _ := ClosedSub.ext rfl
  map_mul' _ _ := ClosedSub.ext rfl
  map_star' _ := ClosedSub.ext rfl

theorem exists_linkingTransfer :
    ∃ ψ : LinkingSub μ L ν B.alg.action π →⋆ₙₐ[ℂ] LinkingSub μ L ν B'.alg.action π',
      (∀ (g : HaarCrossedProduct B.alg.action ν)
          (h : baseBlock μ L ν (baseIntegrated L ν B.alg.action π g) ∈
            linkingAlgebra μ L ν B.alg.action π),
        (ψ (ClosedSub.mk _ h)).val = baseBlock μ L ν (baseIntegrated L ν B'.alg.action π'
          (HaarCrossedProduct.mapCoefficients f.toHom.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom f.toHom) f.equivariant g))) ∧
      ∀ (g : HaarCrossedProduct (inducedAction L B.alg.action) μ)
          (h : inducedBlock μ L ν (inducedIntegrated μ L B.alg.action π g) ∈
            linkingAlgebra μ L ν B.alg.action π),
        (ψ (ClosedSub.mk _ h)).val = inducedBlock μ L ν (inducedIntegrated μ L B'.alg.action π'
          (HaarCrossedProduct.mapCoefficients (ClosedInduction.indHom.{u,v} L f).toHom.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom (ClosedInduction.indHom.{u,v} L f).toHom)
            (ClosedInduction.indHom.{u,v} L f).equivariant g)) := by
  have i₁ : ∀ d, (leftProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')).comp (sumRepresentationPair.{u,v} L f d) =
      (π d).comp (leftProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')) := leftProjection_sumRepresentationPair.{u,v} L f
  have i₂ : ∀ d, (rightProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')).comp (sumRepresentationPair.{u,v} L f d) =
      ((π').comp f.toHom d).comp (rightProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')) :=
    rightProjection_sumRepresentationPair.{u,v} L f
  have c₁ : (leftProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')).comp (adjoint (leftProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B'))) =
      ContinuousLinearMap.id ℂ (transferSpace.{u,v} L B) := leftProjection_coisometry.{u,v} L
  have c₂ : (rightProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')).comp (adjoint (rightProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B'))) =
      ContinuousLinearMap.id ℂ (transferSpace.{u,v} L B') := rightProjection_coisometry.{u,v} L
  have hτi : Injective (sumRepresentationPair.{u,v} L f) := sumRepresentationPair_injective.{u,v} L f
  have hπi : Injective π := faithfulCoefficientRepresentation_injective _
  refine (exists_starHom_of_bijective
    (compressionSubHom.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) π (leftProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')) i₁ c₁)
    ⟨compressionSubHom_injective.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) π _ i₁ c₁ hτi hπi,
      compressionSubHom_surjective.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) π _ i₁ c₁ hτi hπi⟩
    (compressionSubHom.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) ((π').comp f.toHom)
      (rightProjection (transferSpace.{u,v} L B) (transferSpace.{u,v} L B')) i₂ c₂)
    (linkingSubInclusion.{u,v} μ L ν f)).elim fun ψ hψ => ⟨ψ, fun g h => ?_, fun g h => ?_⟩
  · have ha : baseBlock μ L ν (baseIntegrated L ν B.alg.action (sumRepresentationPair.{u,v} L f) g) ∈
        linkingAlgebra μ L ν B.alg.action (sumRepresentationPair.{u,v} L f) :=
      base_block_mem μ L ν B.alg.action _ _ (baseIntegrated_mem L ν B.alg.action _ g)
    refine (congrArg ClosedSub.val (hψ (ClosedSub.mk _ ha) (ClosedSub.mk _ h) (ClosedSub.ext
      (compressionSubHom_base.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) π _ i₁ c₁ g ha)))).trans ?_
    exact (compressionSubHom_base.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) ((π').comp f.toHom)
      _ i₂ c₂ g ha).trans (congrArg (baseBlock μ L ν)
      (regularIntegrated_mapCoefficients ν f.toHom f.equivariant π' g))
  · have ha : inducedBlock μ L ν
          (inducedIntegrated μ L B.alg.action (sumRepresentationPair.{u,v} L f) g) ∈
        linkingAlgebra μ L ν B.alg.action (sumRepresentationPair.{u,v} L f) :=
      induced_block_mem μ L ν B.alg.action _ _ (inducedIntegrated_mem μ L B.alg.action _ g)
    refine (congrArg ClosedSub.val (hψ (ClosedSub.mk _ ha) (ClosedSub.mk _ h) (ClosedSub.ext
      (compressionSubHom_induced.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) π _ i₁ c₁ g ha)))).trans ?_
    exact (compressionSubHom_induced.{u,v} μ L ν (sumRepresentationPair.{u,v} L f) ((π').comp f.toHom)
      _ i₂ c₂ g ha).trans (congrArg (inducedBlock μ L ν)
      (regularIntegrated_mapCoefficients μ (ClosedInduction.indHom.{u,v} L f).toHom
        (ClosedInduction.indHom.{u,v} L f).equivariant (pointRepresentation L B'.alg.action π' 1) g))

end Bost.Criterion.Haar.Green

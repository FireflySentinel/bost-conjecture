module

public import Bost.Criterion.Haar.GreenCompression
public import Bost.Criterion.Haar.GreenCornerK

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

local instance transferCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

abbrev transferSpace (B : Obj.{max u v} ℂ L) : Type (max u v) :=
  (faithfulCoefficientHilbert B.alg.carrier).Carrier

variable {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B')

local notation "H" => transferSpace L B
local notation "H'" => transferSpace L B'

local notation "π" => faithfulCoefficientRepresentation B.alg.carrier
local notation "π'" => faithfulCoefficientRepresentation B'.alg.carrier

def sumRepresentationPair : B.alg.carrier →⋆ₙₐ[ℂ] (WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H')) := by
  let ρ := π
  let σ : B.alg.carrier →⋆ₙₐ[ℂ] (H' →L[ℂ] H') := (π').comp f.toHom
  let J₁ := leftInclusion H H'
  let J₂ := rightInclusion H H'
  let P₁ := leftProjection H H'
  let P₂ := rightProjection H H'
  refine
    { toFun := fun d => J₁.comp ((ρ d).comp P₁) + J₂.comp ((σ d).comp P₂)
      map_smul' := fun r d => ?_
      map_zero' := ?_
      map_add' := fun a b => ?_
      map_mul' := fun a b => ?_
      map_star' := fun d => ?_ }
  · change J₁.comp ((ρ (r • d)).comp P₁) + J₂.comp ((σ (r • d)).comp P₂) =
      r • (J₁.comp ((ρ d).comp P₁) + J₂.comp ((σ d).comp P₂))
    rw [map_smul, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, smul_add]
  · rw [map_zero, map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, add_zero]
  · rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    abel
  · refine ContinuousLinearMap.ext fun x => ?_
    have h₁ (u : H) (w : H') : P₁ (J₁ u + J₂ w) = u := by
      change u + 0 = u
      exact add_zero _
    have h₂ (u : H) (w : H') : P₂ (J₁ u + J₂ w) = w := by
      change 0 + w = w
      exact zero_add _
    change J₁ (ρ (a * b) (P₁ x)) + J₂ (σ (a * b) (P₂ x)) =
      J₁ (ρ a (P₁ (J₁ (ρ b (P₁ x)) + J₂ (σ b (P₂ x))))) +
        J₂ (σ a (P₂ (J₁ (ρ b (P₁ x)) + J₂ (σ b (P₂ x)))))
    rw [h₁, h₂, map_mul, map_mul]
    rfl
  · change J₁.comp ((ρ (star d)).comp P₁) + J₂.comp ((σ (star d)).comp P₂) =
      star (J₁.comp ((ρ d).comp P₁) + J₂.comp ((σ d).comp P₂))
    rw [map_star, map_star, star_eq_adjoint, star_eq_adjoint, star_eq_adjoint, map_add,
      adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
      adjoint_leftProjection, adjoint_rightInclusion, adjoint_rightProjection,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem leftProjection_sumRepresentationPair (d : B.alg.carrier) :
    (leftProjection H H').comp (sumRepresentationPair L f d) =
      (π d).comp (leftProjection H H') := by
  refine ContinuousLinearMap.ext fun x => ?_
  change π d (leftProjection H H' x) + 0 = π d (leftProjection H H' x)
  exact add_zero _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem rightProjection_sumRepresentationPair (d : B.alg.carrier) :
    (rightProjection H H').comp (sumRepresentationPair L f d) =
      ((π').comp f.toHom d).comp (rightProjection H H') := by
  refine ContinuousLinearMap.ext fun x => ?_
  change 0 + π' (f.toHom d) (rightProjection H H' x) = π' (f.toHom d) (rightProjection H H' x)
  exact zero_add _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem leftProjection_coisometry :
    (leftProjection H H').comp (adjoint (leftProjection H H')) = ContinuousLinearMap.id ℂ H := by
  rw [adjoint_leftProjection]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem rightProjection_coisometry :
    (rightProjection H H').comp (adjoint (rightProjection H H')) =
      ContinuousLinearMap.id ℂ H' := by
  rw [adjoint_rightProjection]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem sumRepresentationPair_injective : Injective (sumRepresentationPair L f) := by
  intro a b h
  refine faithfulCoefficientRepresentation_injective B.alg.carrier
    (ContinuousLinearMap.ext fun x => ?_)
  have h₁ := congrArg (fun T : WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H') =>
    leftProjection H H' (T (leftInclusion H H' x))) h
  have h₂ (c : B.alg.carrier) :
      leftProjection H H' (sumRepresentationPair L f c (leftInclusion H H' x)) = π c x :=
    DFunLike.congr_fun (leftProjection_sumRepresentationPair L f c) (leftInclusion H H' x)
  exact (h₂ a).symm.trans (h₁.trans (h₂ b))

theorem linkingAlgebra_comp_le :
    linkingAlgebra μ L ν B.alg.action ((π').comp f.toHom) ≤
      linkingAlgebra μ L ν B'.alg.action π' := by
  have hA : baseAlgebra L ν B.alg.action ((π').comp f.toHom) ≤
      baseAlgebra L ν B'.alg.action π' := by
    intro a ha
    refine closure_mono ?_ ha
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (regularIntegrated_mapCoefficients ν f.toHom f.equivariant π' g).symm⟩
  have hC : inducedAlgebra μ L B.alg.action ((π').comp f.toHom) ≤
      inducedAlgebra μ L B'.alg.action π' := by
    intro a ha
    refine closure_mono ?_ ha
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (regularIntegrated_mapCoefficients μ (ClosedInduction.indHom L f).toHom
      (ClosedInduction.indHom L f).equivariant (pointRepresentation L B'.alg.action π' 1) g).symm⟩
  have hX : vectorSpace μ L ν B.alg.action ((π').comp f.toHom) ≤
      vectorSpace μ L ν B'.alg.action π' := by
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨ξ, rfl⟩
    have hf₀ : f.toHom 0 = 0 := map_zero _
    let η : C_c(G, B'.alg.carrier) :=
      { toFun := fun x => f.toHom (ξ x)
        continuous_toFun := (continuous_nonUnitalCStarHom f.toHom).comp ξ.continuous
        hasCompactSupport' := ξ.hasCompactSupport.comp_left hf₀ }
    refine ⟨η, ?_⟩
    have h : creationKernel L B'.alg.action π' η =
        creationKernel L B.alg.action ((π').comp f.toHom) ξ := by
      ext1 p
      change π' (B'.alg.action p.2⁻¹ (f.toHom (ξ (p.1 * (p.2 : G)⁻¹)))) =
        π' (f.toHom (B.alg.action p.2⁻¹ (ξ (p.1 * (p.2 : G)⁻¹))))
      rw [f.equivariant]
    change kernelCLM μ ν (creationKernel L B'.alg.action π' η) =
      kernelCLM μ ν (creationKernel L B.alg.action ((π').comp f.toHom) ξ)
    rw [h]
  intro z hz
  exact ⟨hA hz.1, hX hz.2.1, hX hz.2.2.1, hC hz.2.2.2⟩

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] hL [IsProbabilityMeasure ν]
  [InnerRegular ν] in
theorem compression_base_integrated {K K' : Type (max u v)} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (σ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (σ' : B.alg.carrier →⋆ₙₐ[ℂ] (K' →L[ℂ] K')) (V : K →L[ℂ] K')
    (hV : ∀ d, V.comp (σ d) = (σ' d).comp V)
    (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ K')
    (g : HaarCrossedProduct B.alg.action ν) :
    (V.compLpL 2 ν).comp ((baseIntegrated L ν B.alg.action σ g).comp ((adjoint V).compLpL 2 ν)) =
      baseIntegrated L ν B.alg.action σ' g := by
  rw [← ContinuousLinearMap.comp_assoc, base_intertwine L ν B.alg.action σ σ' V hV g,
    ContinuousLinearMap.comp_assoc, compLpL_comp_eq_id ν V (adjoint V) hV₁,
    ContinuousLinearMap.comp_id]

omit [InnerRegular μ] hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] in
theorem compression_induced_integrated {K K' : Type (max u v)} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (σ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (σ' : B.alg.carrier →⋆ₙₐ[ℂ] (K' →L[ℂ] K')) (V : K →L[ℂ] K')
    (hV : ∀ d, V.comp (σ d) = (σ' d).comp V)
    (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ K')
    (g : HaarCrossedProduct (inducedAction L B.alg.action) μ) :
    (V.compLpL 2 μ).comp ((inducedIntegrated μ L B.alg.action σ g).comp
      ((adjoint V).compLpL 2 μ)) = inducedIntegrated μ L B.alg.action σ' g := by
  rw [← ContinuousLinearMap.comp_assoc, induced_intertwine μ L B.alg.action σ σ' V hV g,
    ContinuousLinearMap.comp_assoc, compLpL_comp_eq_id μ V (adjoint V) hV₁,
    ContinuousLinearMap.comp_id]

end Bost.Criterion.Haar.Green

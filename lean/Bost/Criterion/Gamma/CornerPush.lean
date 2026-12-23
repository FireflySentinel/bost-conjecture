module

public import Bost.Criterion.Gamma.CornerAssemblyFacts
public import Bost.Criterion.Gamma.CornerTarget

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Bost.TopSide
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder

attribute [local instance] Bost.Criterion.Haar.reducedCarrierCStar Bost.Criterion.Haar.reducedCarrierRing
  Bost.Criterion.Haar.reducedCarrierModule Bost.Criterion.Haar.reducedCarrierAdd

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

def pushProduct {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (K : Obj.{max u v} ℂ G)
    (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (p : HaarCrossedProduct (spaceObj ℂ Y).alg.action μ) (hp : p * p = p) (hps : star p = p) :
    reducedCarrier μ D →⋆ₙₐ[ℂ] reducedCarrier μ K where
  toFun r := universalReducedHaarMap μ ψ.toHom ψ.equivariant
    (productHom μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl) p hp hps r)
  map_zero' := by
    refine (congrArg (universalReducedHaarMap μ ψ.toHom ψ.equivariant) ?_).trans (map_zero _)
    exact map_zero _
  map_add' a b := by
    refine (congrArg (universalReducedHaarMap μ ψ.toHom ψ.equivariant) ?_).trans (map_add _ _ _)
    exact map_add _ a b
  map_mul' a b := by
    refine (congrArg (universalReducedHaarMap μ ψ.toHom ψ.equivariant) ?_).trans (map_mul _ _ _)
    exact map_mul _ a b
  map_smul' k a := by
    refine (congrArg (universalReducedHaarMap μ ψ.toHom ψ.equivariant) ?_).trans (map_smul _ _ _)
    exact map_smul _ k a
  map_star' a := by
    refine (congrArg (universalReducedHaarMap μ ψ.toHom ψ.equivariant) ?_).trans (map_star _ _)
    exact map_star _ a

theorem pushProduct_comparison {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D))
    (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (hψ : ∀ (f : C₀(Y,ℂ)) (r : reducedCarrier μ D),
      σ' (ψ.toHom (tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) f r)) =
        cornerCentral μ D θ f * cornerLeft μ D r)
    (r : reducedCarrier μ D) :
    (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier)
      σ' (faithfulCoefficientRepresentation_injective K.alg.carrier)
      (pushProduct μ D Y K ψ (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _)
        (c.projection_selfAdjoint ℂ) r)).val =
      (cutoffIsometry c (cornerCentral μ D θ)).comp
        ((cornerLeft μ D r).comp (ContinuousLinearMap.adjoint
          (cutoffIsometry c (cornerCentral μ D θ)))) :=
  target_comparison μ D Y θ c K σ' ψ hψ r

end Bost.Criterion.Gamma

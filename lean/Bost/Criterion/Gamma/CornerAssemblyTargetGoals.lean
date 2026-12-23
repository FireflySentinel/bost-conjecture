module

public import Bost.Criterion.Gamma.CornerAssemblyDefs
public import Bost.Criterion.Gamma.CornerAssemblyTarget

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace Pointwise CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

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
  Bost.LocallyCompact.faithfulCoefficientRepresentation Bost.Criterion.Gamma.cornerHilbert

theorem corner_target_goal {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (hψ : ∀ (f : C₀(Y,ℂ)) (r : reducedCarrier μ D),
      σ' (ψ.toHom (tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) f r)) =
        cornerCentral.{max u v,v} μ D θ f * cornerLeft.{max u v,v} μ D r)
    (r : reducedCarrier μ D) :
    cornerRepresentation.{u,v} μ D K σ'
      (((universalReducedHaarMap μ ψ.toHom ψ.equivariant).comp
        (productHom μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl)
          (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _)
          (c.projection_selfAdjoint ℂ))) r) =
      (cornerTargetIsometry.{u,v} μ D Y θ c).comp
        ((cornerLambda.{u,v} μ D r).comp (adjoint (cornerTargetIsometry.{u,v} μ D Y θ c))) :=
  corner_target_representation.{u,v} μ D Y θ c K σ' ψ hψ r

theorem corner_mixed_goal {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (t : Regular.Space.{max u v,v} μ D →L[ℂ] K.alg.carrier)
    (ht : ∀ (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert.{max u v,v} μ D),
      σ' (t (Regular.columnIn.{max u v,v} μ D ζ)) w =
        cornerFirst.{max u v,v} μ D (columnValue μ D (adjoint (cornerSecond.{max u v,v} μ D) w) ζ))
    (hte : ∀ (g : G) (x : Regular.Space.{max u v,v} μ D),
      K.alg.action g (t x) = t (Regular.actCLM μ D g x))
    (hσ : Function.Injective σ') (r : reducedCarrier μ D) :
    ∃ x : reducedCarrier μ K,
      cornerRepresentation.{u,v} μ D K σ' x =
        (cornerTargetIsometry.{u,v} μ D Y θ c).comp
          ((cornerLambda.{u,v} μ D r).comp (adjoint (sourceIsometry.{max u v,v} μ D))) :=
  corner_mixed_representation.{u,v} μ D Y θ c K σ' t ht hte hσ r

end Bost.Criterion.Gamma

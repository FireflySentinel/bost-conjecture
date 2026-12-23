module

public import Bost.Criterion.Gamma.CornerAssemblyRange
public import Bost.Criterion.Gamma.CornerTarget
public import Bost.Criterion.Gamma.CornerLeft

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

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem corner_target_representation {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (hψ : ∀ (f : C₀(Y,ℂ)) (r : reducedCarrier μ D),
      σ' (ψ.toHom (tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) f r)) =
        cornerCentral.{max u v,v} μ D θ f * cornerLeft.{max u v,v} μ D r)
    (r : reducedCarrier μ D) :
    (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier)
      σ' (faithfulCoefficientRepresentation_injective K.alg.carrier)
      (universalReducedHaarMap μ ψ.toHom ψ.equivariant
        (productHom μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl)
          (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _) (c.projection_selfAdjoint ℂ)
          r))).val =
      ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)).comp
        ((cornerRegular.{max u v,v} μ D r).comp
          (adjoint ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp
            (cornerFirst.{max u v,v} μ D)))) := by
  refine (target_comparison.{u,v} μ D Y θ c K σ' ψ hψ r).trans ?_
  rw [adjoint_comp, cornerLeft_eq]
  rfl

theorem corner_mixed_representation {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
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
      (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
          (faithfulCoefficientRepresentation_injective K.alg.carrier) x).val =
        ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)).comp
          ((cornerRegular.{max u v,v} μ D r).comp (adjoint (sourceIsometry.{max u v,v} μ D))) := by
  rw [adjoint_sourceIsometry]
  exact corner_sandwich_mem_range.{u,v} μ D Y θ c K σ' t ht hte hσ r

end Bost.Criterion.Gamma

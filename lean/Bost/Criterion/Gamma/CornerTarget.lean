module

public import Bost.Criterion.Gamma.CornerSetup
public import Bost.Criterion.Gamma.CutoffIntegrated
public import Bost.Criterion.Gamma.CrossedTensor
public import Bost.Criterion.Haar.Objects
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula
public import Bost.TopSide.Cocompact
public import Bost.Criterion.Gamma.CornerCutoff
public import Bost.Criterion.Gamma.CornerIntegrand
public import Bost.Criterion.Gamma.CornerGeneric

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Bost.TopSide
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder

theorem target_comparison {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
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
      (universalReducedHaarMap μ ψ.toHom ψ.equivariant
        (productHom μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl)
          (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _) (c.projection_selfAdjoint ℂ)
          r))).val =
      (cutoffIsometry c (cornerCentral μ D θ)).comp
        ((cornerLeft μ D r).comp (adjoint (cutoffIsometry c (cornerCentral μ D θ)))) := by
  refine (congrArg (fun z => ((haarReducedRegularComparison K.alg.action μ
      (faithfulCoefficientRepresentation K.alg.carrier) σ'
      (faithfulCoefficientRepresentation_injective K.alg.carrier))
      (universalReducedHaarMap μ ψ.toHom ψ.equivariant z)).val)
    (productHom_apply μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl)
      (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _) (c.projection_selfAdjoint ℂ) r)).trans
    ?_
  refine (comparison_coefficientMap μ σ' ψ.toHom ψ.equivariant
    (productElement μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (c.projection ℂ (-1/2)) r)).trans
    (integratedHaar_eq_cutoffIsometry c (cornerCentral μ D θ) K.alg.action
      σ'.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ') (cornerLeft μ D r)
      (fun f => commute_cornerCentral μ D θ f r) _ ?_)
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ)
      (α := ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).alg.action) (β := K.alg.action)
      ψ.toHom.toNonUnitalAlgHom (continuous_nonUnitalCStarHom ψ.toHom) ψ.equivariant
      (productElement μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (c.projection ℂ (-1/2)) r),
    target_integrand μ D Y θ c K σ' ψ hψ r] with g h₂ h₅
  intro x
  exact (congrArg (fun a => σ' (K.alg.action x⁻¹ a)) h₂).trans (h₅ x)

end Bost.Criterion.Gamma

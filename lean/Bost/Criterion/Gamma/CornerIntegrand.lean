module

public import Bost.Criterion.Gamma.CornerSetup
public import Bost.Criterion.Gamma.CutoffIntegrated
public import Bost.Criterion.Gamma.CrossedTensor
public import Bost.Criterion.Haar.Objects
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula
public import Bost.TopSide.Cocompact
public import Bost.Criterion.Gamma.CornerCutoff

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

theorem target_integrand {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D))
    (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (hψ : ∀ (f : C₀(Y,ℂ)) (r : reducedCarrier μ D),
      σ' (ψ.toHom (tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) f r)) =
        cornerCentral μ D θ f * cornerLeft μ D r)
    (r : reducedCarrier μ D) :
    ∀ᵐ g ∂μ, ∀ x : G, σ' (K.alg.action x⁻¹ (ψ.toHom
      (productElement μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (c.projection ℂ (-1/2)) r g))) =
      (modularWeight g : ℂ) •
        (cornerCentral μ D θ (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) * cornerLeft μ D r) := by
  have hp : (c.projection ℂ (-1/2) : G → C₀(Y,ℂ)) =ᵐ[μ] c.coefficient ℂ (-1/2) :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  filter_upwards [productElement_ae μ (spaceObj ℂ Y) (reducedTrivialObj μ G D)
    (c.projection ℂ (-1/2)) r, hp] with g h₃ h₄
  intro x
  have h₅ : (spaceObj ℂ Y).alg.action x⁻¹ (c.coefficient ℂ (-1/2) g) =
      (show (spaceObj ℂ Y).alg.carrier from (modularWeight g : ℂ) •
        (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x))) :=
    action_cutoffCoefficient c x g
  have h₆ : (productElement μ (spaceObj ℂ Y) (reducedTrivialObj μ G D)
      (c.projection ℂ (-1/2)) r) g =
      tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) (c.coefficient ℂ (-1/2) g) r :=
    h₃.trans (congrArg (fun b => tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) b r) h₄)
  have h₇ : ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).alg.action x⁻¹
      ((productElement μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (c.projection ℂ (-1/2)) r) g) =
      (modularWeight g : ℂ) • tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D)
        (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) r :=
    (congrArg _ h₆).trans ((action_tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D)
      (fun _ _ => rfl) x⁻¹ _ r).trans ((congrArg (fun b => tensorElement (spaceObj ℂ Y)
      (reducedTrivialObj μ G D) b r) h₅).trans (tensorElement_smul_left (spaceObj ℂ Y)
      (reducedTrivialObj μ G D) (modularWeight g : ℂ) _ r)))
  refine (congrArg σ' ((ψ.equivariant x⁻¹ _).symm.trans (congrArg ψ.toHom h₇))).trans ?_
  exact (congrArg σ' (map_smul ψ.toHom _ _)).trans ((map_smul σ' _ _).trans
    (congrArg _ (hψ _ _)))

end Bost.Criterion.Gamma

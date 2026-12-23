module

public import Bost.Criterion.Gamma.CornerAssemblyDefs
public import Bost.Criterion.Gamma.CornerAssemblyIsometry
public import Bost.Criterion.Gamma.CornerAssemblySource
public import Bost.Criterion.Gamma.CornerAssemblyTargetGoals
public import Bost.Criterion.Gamma.CornerCriterion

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

attribute [local instance] Bost.Criterion.Haar.reducedCarrierCStar Bost.Criterion.Haar.reducedCarrierRing
  Bost.Criterion.Haar.reducedCarrierModule Bost.Criterion.Haar.reducedCarrierAdd

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation Bost.Criterion.Gamma.cornerHilbert

theorem exists_descent_cornerIsometry {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (hσ : Function.Injective σ')
    (m : EquivHom D K) (ψ : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) K)
    (t : Regular.Space.{max u v,v} μ D →L[ℂ] K.alg.carrier)
    (ht : ∀ (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert.{max u v,v} μ D),
      σ' (t (Regular.columnIn.{max u v,v} μ D ζ)) w =
        cornerFirst.{max u v,v} μ D (columnValue μ D (adjoint (cornerSecond.{max u v,v} μ D) w) ζ))
    (hte : ∀ (g : G) (x : Regular.Space.{max u v,v} μ D),
      K.alg.action g (t x) = t (Regular.actCLM μ D g x))
    (hsecond : ∀ (d : D.alg.carrier) (z : essentialHilbert D),
      σ' (m.toHom d) (cornerSecond.{max u v,v} μ D z) = cornerSecond.{max u v,v} μ D (essentialCoefficient D d z))
    (hfirst : ∀ (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ),
      σ' (m.toHom d) (cornerFirst.{max u v,v} μ D y) = 0)
    (hψ : ∀ (f : C₀(Y,ℂ)) (r : reducedCarrier μ D),
      σ' (ψ.toHom (tensorElement (spaceObj ℂ Y) (reducedTrivialObj μ G D) f r)) =
        cornerCentral.{max u v,v} μ D θ f * cornerLeft.{max u v,v} μ D r) :
    ∃ w : reducedCarrier μ D →ₗ[ℂ] reducedCarrier μ K,
      CornerIsometry (universalReducedHaarMap μ m.toHom m.equivariant)
        ((universalReducedHaarMap μ ψ.toHom ψ.equivariant).comp
          (productHom μ (spaceObj ℂ Y) (reducedTrivialObj μ G D) (fun _ _ => rfl)
            (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _)
            (c.projection_selfAdjoint ℂ))) w := by
  exact exists_cornerIsometry_of_representation _ _ (cornerRepresentation.{u,v} μ D K σ')
    (cornerRepresentation_injective.{u,v} μ D K σ' hσ) (cornerLambda.{u,v} μ D)
    (sourceIsometry.{max u v,v} μ D) (cornerTargetIsometry.{u,v} μ D Y θ c)
    (fun z => adjoint_sourceIsometry_sourceIsometry.{u,v} μ D z)
    (fun z => adjoint_cornerTargetIsometry_cornerTargetIsometry.{u,v} μ D Y θ c z)
    (fun z => adjoint_cornerTargetIsometry_sourceIsometry.{u,v} μ D Y θ c z)
    (fun r => cornerRepresentation_source.{u,v} μ D K σ' m hsecond hfirst r)
    (fun r => corner_target_goal.{u,v} μ D Y θ c K σ' ψ hψ r)
    (fun r => corner_mixed_goal.{u,v} μ D Y θ c K σ' t ht hte hσ r)

end Bost.Criterion.Gamma

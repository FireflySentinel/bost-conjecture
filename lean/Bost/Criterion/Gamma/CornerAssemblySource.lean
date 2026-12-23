module

public import Bost.Criterion.Gamma.CornerAssemblyDefs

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

theorem cornerRepresentation_source (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (m : EquivHom D K)
    (hsecond : ∀ (d : D.alg.carrier) (z : essentialHilbert D),
      σ' (m.toHom d) (cornerSecond.{max u v,v} μ D z) = cornerSecond.{max u v,v} μ D (essentialCoefficient D d z))
    (hfirst : ∀ (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ),
      σ' (m.toHom d) (cornerFirst.{max u v,v} μ D y) = 0)
    (r : reducedCarrier μ D) :
    cornerRepresentation.{u,v} μ D K σ' (universalReducedHaarMap μ m.toHom m.equivariant r) =
      sourceIsometry.{max u v,v} μ D ∘L cornerLambda.{u,v} μ D r ∘L adjoint (sourceIsometry.{max u v,v} μ D) :=
  (source_comparison μ D K σ' m hsecond hfirst r).trans
    (congrArg₂ (fun a b => sourceIsometry.{max u v,v} μ D ∘L a ∘L b)
      (cornerLambda_apply.{u,v} μ D r).symm (adjoint_sourceIsometry μ D).symm)

end Bost.Criterion.Gamma

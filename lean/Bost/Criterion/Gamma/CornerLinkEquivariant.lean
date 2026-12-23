module

public import Bost.Criterion.Gamma.CornerLinkAction
public import Bost.Criterion.Gamma.LiftEquivariant

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v w

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] reducedTrivialObj OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem moduleLift_translate {Z A : Type w} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra A] [SeparableSpace A]
    {G : Type v} [Group G] {B : Type w} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace ℂ B] [StarModule ℂ B] {γ : IsometricAction ℂ G B}
    (E : EquivariantHilbertModule.{w} γ)
    (ρ : C₀(Z,ℂ) →⋆ₙₐ[ℂ] E.hilbert.adjointable) (π : A →⋆ₙₐ[ℂ] E.hilbert.adjointable)
    (hc : ∀ f a, ρ f * π a = π a * ρ f)
    (α : IsometricAction ℂ G C₀(Z,ℂ)) [α.PreservesStar]
    (β : IsometricAction ℂ G A) [β.PreservesStar] (hβ : ∀ g x, β g x = x) (g : G)
    (he : ∀ f x, E.translateMap g (ρ f * π x).val = (ρ (α g f) * π x).val)
    (z : External.Tensor C₀(Z,ℂ) A) :
    E.translate g (moduleLift E.hilbert ρ π hc z) =
      moduleLift E.hilbert ρ π hc (External.tensorAction α β g z) :=
  Subtype.ext (Regular.moduleLift_equivariant E.hilbert ρ π hc α β hβ g (E.translateMap g) he z)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

attribute [local instance] cornerLinkOrder cornerLinkStarOrder cornerLinkFact

omit [ProperSMul G S] in
theorem linkAction_equivariant (g : G) (z) :
    (linkModule.{u,v} μ D).translate g (linkAction.{u,v} μ D Y θ z) =
      linkAction.{u,v} μ D Y θ (((spaceObj.{max u v,v} ℂ Y).tensor
        (reducedTrivialObj.{max u v,v,v} μ G D)).alg.action g z) := by
  have : (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)).PreservesStar :=
    Statement.functionAlgebra_preservesStar Y
  exact moduleLift_translate (linkModule.{u,v} μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
    (reducedTrivialObj.{max u v,v,v} μ G D).alg.action (Regular.reducedTrivialObj_action μ D) g
    (fun f x => ContinuousLinearMap.ext (Regular.act_central_mul μ D Y θ g f x)) z

end Bost.Criterion.Gamma

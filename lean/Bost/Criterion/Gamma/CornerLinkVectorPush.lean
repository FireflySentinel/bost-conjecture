module

public import Bost.Criterion.Gamma.CornerLinkRep
public import Bost.Criterion.Gamma.CornerContinuity
public import Bost.Criterion.Gamma.CornerCentral
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Criterion.Gamma.CrossedTensor
public import Bost.Criterion.Gamma.CornerDiag

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar Criterion.Haar

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

private theorem linkHom_operator
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (D : Obj.{max u v} ℂ G) {X : Obj.{max u v} ℂ G}
    (act : G → (Regular.coeffModule μ D).V ≃ₗᵢ[ℂ] (Regular.coeffModule μ D).V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g ((Regular.coeffModule μ D).right b x) =
      (Regular.coeffModule μ D).right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, (Regular.coeffModule μ D).inner (act g x) (act g y) =
      D.alg.action g ((Regular.coeffModule μ D).inner x y))
    [(Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul act_right
      act_inner).StronglyContinuous]
    (hcg : (Regular.coeffModule μ D).CountablyGenerated)
    (φ : X.alg.carrier →⋆ₙₐ[ℂ] (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.adjointable)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (heφ : ∀ (g : G) a, (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).translate g (φ a) = φ (X.alg.action g a))
    (hφC : ∀ a, (φ a).val ∈ (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.compactOperators)
    (a : X.alg.carrier) :
    cornerOperator.{u,v} μ D
        (((linkHom (X := X) (Y := D) (Regular.genericModule D (Regular.coeffModule μ D) act act_one
          act_mul act_right act_inner) hcg φ hφ heφ hφC).toHom a).val) =
      cornerOperator.{u,v} μ D (cornerDiag μ D (φ a)) := by
  refine congrArg (cornerOperator.{u,v} μ D) ?_
  refine Subtype.ext (ContinuousLinearMap.ext fun z => SumSpace.ext rfl ?_)
  change (0 : D.alg.carrier) * (show D.alg.carrier from z.2) = 0
  exact zero_mul _

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

attribute [local instance] cornerLinkOrder cornerLinkStarOrder cornerLinkFact

local instance linkPushGenericContinuous : (Regular.genericModule D (Regular.coeffModule μ D) (Regular.act μ D)
    (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right
    (Regular.equivariant μ D).act_inner).StronglyContinuous :=
  ⟨Regular.continuous_act μ D⟩

attribute [local irreducible] reducedTrivialObj in
private theorem linkRep_linkPush_value
    (a : ((spaceObj ℂ Y).tensor (reducedTrivialObj.{max u v,v,v} μ G D)).alg.carrier) :
    linkRep.{u,v} μ D Y θ ((linkPush.{u,v} μ D Y θ).toHom a) =
      cornerOperator.{u,v} μ D (cornerDiag μ D (linkAction.{u,v} μ D Y θ a)) := by
  unfold linkPush
  exact linkHom_operator.{u,v} μ D (X := (spaceObj ℂ Y).tensor (reducedTrivialObj.{max u v,v,v} μ G D))
    (Regular.act μ D) (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D)
    (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner
    (Regular.countablyGenerated_coeffModule μ D) (linkAction μ D Y θ) (linkAction_bound μ D Y θ)
    (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ) a

theorem linkRep_linkPush (f : C₀(Y,ℂ)) (r : reducedCarrier μ D) :
    linkRep.{u,v} μ D Y θ ((linkPush.{u,v} μ D Y θ).toHom
        (tensorElement (spaceObj ℂ Y) (reducedTrivialObj.{max u v,v,v} μ G D) f r)) =
      cornerCentral.{u,v} μ D θ f * cornerLeft.{u,v} μ D r := by
  refine (linkRep_linkPush_value.{u,v} μ D Y θ
    (tensorElement (spaceObj ℂ Y) (reducedTrivialObj.{max u v,v,v} μ G D) f r)).trans ?_
  refine (congrArg (fun T => cornerOperator.{u,v} μ D (cornerDiag μ D T))
    (moduleLift_elementary _ _ _ _ f (show (reducedTrivialObj.{max u v,v,v} μ G D).alg.carrier from r))).trans ?_
  rw [map_mul, map_mul]
  rfl

end Bost.Criterion.Gamma

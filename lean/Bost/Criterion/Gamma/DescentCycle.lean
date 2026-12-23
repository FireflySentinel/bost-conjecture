module

public import Bost.Criterion.Gamma.KKClass
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter ContinuousLinearMap Set
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

def toTrivial (z : reducedCarrier μ D) : (reducedTrivialObj μ G D).alg.carrier := z

omit [ContinuousSMul G S] [ProperSMul G S] in
theorem cycleRepresentation_elementary (h : C₀(Y,ℂ)) (z : reducedCarrier μ D) (x : Space μ D) :
    (cycleRepresentation μ D θ
        (External.shrinkUp (minimalElementary h (toTrivial μ D z)))).val x =
      multiplyOp μ D (θ.hom h) (leftOp μ D z x) :=
  congrArg (fun T : (coeffModule μ D).adjointable => T.val x)
    (moduleLift_elementary (coeffModule μ D) (centralRepresentation μ D θ) (objRepresentation μ D)
      (objRepresentation_commute μ D θ) h (toTrivial μ D z))

attribute [local irreducible] reducedTrivialObj

def descentCycle : ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).Cycle D :=
  genericCycle Y (reducedTrivialObj μ G D) D (coeffModule μ D) (act μ D)
    (actCLM_one μ D) (actCLM_mul μ D) (equivariant μ D).act_right (equivariant μ D).act_inner
    (continuous_act μ D) (countablyGenerated_coeffModule μ D)
    (centralRepresentation μ D θ) (objRepresentation μ D) (objRepresentation_commute μ D θ)
    (reducedTrivialObj_action μ D) (act_central_mul μ D Y θ) (compact_central_mul μ D Y θ)

theorem descentKKClass_eq : descentKKClass μ D Y θ = cls (descentCycle μ D Y θ) := rfl

theorem descentCycle_elementary (h : C₀(Y,ℂ)) (z : reducedCarrier μ D) (x : Space μ D) :
    (descentCycle μ D Y θ).representation
        (External.shrinkUp (minimalElementary h (toTrivial μ D z))) x =
      multiplyOp μ D (θ.hom h) (leftOp μ D z x) :=
  cycleRepresentation_elementary μ D Y θ h z x

end Bost.Criterion.Gamma.Regular

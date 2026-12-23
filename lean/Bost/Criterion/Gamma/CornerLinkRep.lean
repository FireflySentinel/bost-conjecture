module

public import Bost.Criterion.Gamma.CornerLinkDef
public import Bost.Criterion.Gamma.CornerLinkRepGeneric

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar KK.Factorization
  Criterion.Universal OAI.WeakPureInfiniteness

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] reducedTrivialObj OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

attribute [local instance] cornerLinkOrder cornerLinkStarOrder cornerLinkFact

local instance linkRepGenericContinuous : (Regular.genericModule D (Regular.coeffModule μ D) (Regular.act μ D)
    (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right
    (Regular.equivariant μ D).act_inner).StronglyContinuous :=
  ⟨Regular.continuous_act μ D⟩

def linkRep : (linkObj.{u,v} μ D Y θ).alg.carrier →⋆ₙₐ[ℂ]
    (cornerHilbert.{u,v} μ D →L[ℂ] cornerHilbert.{u,v} μ D) :=
  (cornerOperator.{u,v} μ D).comp
    (NonUnitalStarSubalgebraClass.subtype (compact (linkData.{u,v} μ D Y θ).E))

theorem linkRep_injective : Function.Injective (linkRep.{u,v} μ D Y θ) :=
  (ModuleRep.operator_injective (Regular.coeffModule μ D) (essentialHilbert D)
    (essentialCoefficient D) (essentialCoefficient_injective D)).comp Subtype.val_injective

theorem linkRep_second (d : D.alg.carrier) (z : essentialHilbert D) :
    linkRep.{u,v} μ D Y θ ((linkInclusion.{u,v} μ D Y θ).toHom d) (cornerSecond.{u,v} μ D z) =
      cornerSecond.{u,v} μ D (essentialCoefficient D d z) :=
  linkCorner_second.{u,v} μ D (X := (spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) (Regular.act μ D) (Regular.actCLM_one μ D)
    (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner
    (Regular.countablyGenerated_coeffModule μ D) (linkAction μ D Y θ) (linkAction_bound μ D Y θ)
    (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ) d z

theorem linkRep_first (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ) :
    linkRep.{u,v} μ D Y θ ((linkInclusion.{u,v} μ D Y θ).toHom d) (cornerFirst.{u,v} μ D y) = 0 :=
  linkCorner_first.{u,v} μ D (X := (spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) (Regular.act μ D) (Regular.actCLM_one μ D)
    (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner
    (Regular.countablyGenerated_coeffModule μ D) (linkAction μ D Y θ) (linkAction_bound μ D Y θ)
    (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ) d y

end Bost.Criterion.Gamma

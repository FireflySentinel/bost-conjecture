module

public import Bost.Criterion.Gamma.CornerLinkDef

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

attribute [local instance] cornerLinkOrder cornerLinkStarOrder cornerLinkFact linkModuleContinuous

attribute [local irreducible] linkCorner linkHom in
theorem descentKKClass_linkInclusion :
    Regular.descentKKClass.{u,v} μ D Y θ ≫ ofHom (linkInclusion.{u,v} μ D Y θ) =
      ofHom (linkPush.{u,v} μ D Y θ) := by
  unfold linkInclusion linkPush linkData
  refine class_corner_of_eq (X := (spaceObj ℂ Y).tensor (reducedTrivialObj.{max u v,v,v} μ G D)) (Y := D)
    (linkModule.{u,v} μ D) (Regular.countablyGenerated_coeffModule μ D) (linkAction.{u,v} μ D Y θ)
    (linkAction_bound μ D Y θ) (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ)
    (Regular.descentKKClass.{u,v} μ D Y θ) ?_
  unfold Regular.descentKKClass Regular.genericClass
  refine CycleEquiv.mk_eq
    { map := ContinuousLinearEquiv.refl ℂ _
      right := fun _ _ => rfl
      inner := fun _ _ => rfl
      action := fun _ _ => rfl
      grading := fun _ => rfl
      representation := fun _ _ => rfl
      operator := fun _ => rfl }

end Bost.Criterion.Gamma

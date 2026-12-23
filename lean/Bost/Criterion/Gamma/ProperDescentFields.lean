module

public import Bost.Criterion.GammaLift.StageFinal
public import Bost.Criterion.Gamma.ProperDescentMapNatural

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External Haar Bost.Criterion.Haar
  Bost.Criterion.Haar.Top Bost.Criterion.GammaLift Bost.Amenable.HigsonKasparov

universe u v

attribute [local instance] Top.group

set_option allowUnsafeReducibility true
attribute [local irreducible] HomotopyGroup.commGroup Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Gamma.reducedFamily OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

def properDescentSectionMap (P : ProperSupportedObject.{max u v,v} G) (φ : C(P.space, S))
    (hφ : ∀ (g : G) (x : P.space), φ (g • x) = g • φ x) (B : Obj.{max u v} ℂ G) :
    (reducedLift.{max u v,v} μ 0).obj (B.tensor P.obj) →+ Top.space S (B.tensor P.obj) :=
  properDescentMap.{u,v} (tensorCentralAction P B) φ hφ μ (descentHom.{u,v} μ)
    (descentHom_natural.{u,v} μ) (descentHom_restrict.{u,v} μ)

theorem assemble_properDescentSectionMap (P : ProperSupportedObject.{max u v,v} G)
    (φ : C(P.space, S)) (hφ : ∀ (g : G) (x : P.space), φ (g • x) = g • φ x)
    (hsec : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
      (z : (reducedLift.{max u v,v} μ 0).obj E),
      (reducedFamily.{u,v} μ S).assemble E (Top.stage L E (descentHom.{u,v} μ E L σ z)) = z)
    (B : Obj.{max u v} ℂ G) (z : (reducedLift.{max u v,v} μ 0).obj (B.tensor P.obj)) :
    (reducedFamily.{u,v} μ S).assemble (B.tensor P.obj)
      (properDescentSectionMap.{u,v} μ P φ hφ B z) = z :=
  assemble_properDescentMap.{u,v} (tensorCentralAction P B) φ hφ μ
    (descentHom.{u,v} μ) (descentHom_natural.{u,v} μ) (descentHom_restrict.{u,v} μ) hsec z

theorem properDescentSectionMap_assemble_dualDirac (hS : IsEGModel.{max u v,v} G S)
    (P : ProperSupportedObject.{max u v,v} G)
    (η : (Obj.unit : Obj.{max u v} ℂ G) ⟶ P.obj) (φ : C(P.space, S))
    (hφ : ∀ (g : G) (x : P.space), φ (g • x) = g • φ x) (Z : CocompactSubspace G S) :
    properDescentSectionMap.{u,v} μ P φ hφ (spaceObj ℂ Z)
        ((reducedFamily.{u,v} μ S).assemble ((spaceObj ℂ Z).tensor P.obj)
          (Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z)))) =
      Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z)) :=
  properDescentMap_dualDirac.{u,v} μ hS P η φ hφ Z

end Bost.Criterion.Gamma

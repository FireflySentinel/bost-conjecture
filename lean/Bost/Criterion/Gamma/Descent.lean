module

public import Bost.Criterion.Gamma.DescentFormal
public import Bost.Criterion.Gamma.KKClass
public import Bost.Criterion.Gamma.RestrictClass
public import Bost.Criterion.Gamma.ReducedCast
public import Bost.KK.ScalarIndex.OmegaEquivalence
public import Bost.KK.Pullback
public import Bost.Criterion.Haar.ReducedLift

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Regular KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (D D' : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y W : CocompactSubspace G S)

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def trivialUnit : EquivHom (Obj.unit : Obj.{max u v} ℂ G)
    (ScalarIndex.scalarObj.{max u v,v} ℂ G) where
  toHom := {
    toFun := fun a => a
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_star' := fun _ => rfl }
  equivariant _ _ := rfl

def reducedClass (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (Obj.unit : Obj.{max u v} ℂ G) ⟶ reducedTrivialObj.{max u v,v,v} μ G D :=
  ofHom trivialUnit ≫ (KK.pullback.{max u v} (𝕜 := ℂ) (1 : G →* ScalarIndex.singletonGroup)
    continuous_const).map (reducedScalarEquiv.{max u v,v} μ D (ScalarIndex.omega_bijective _) z)

theorem reducedClass_add (z z' : (reducedLift.{max u v,v} μ 0).obj D) :
    reducedClass.{u,v} μ D (z + z') = reducedClass.{u,v} μ D z + reducedClass.{u,v} μ D z' := by
  unfold reducedClass
  exact (congrArg (fun y => ofHom trivialUnit ≫ (KK.pullback.{max u v} (𝕜 := ℂ)
      (1 : G →* ScalarIndex.singletonGroup) continuous_const).map y)
    (map_add (reducedScalarEquiv.{max u v,v} μ D (ScalarIndex.omega_bijective _)) z z')).trans
    ((congrArg (ofHom trivialUnit ≫ ·) (Functor.map_add _)).trans
      (Preadditive.comp_add _ _ _ _ _ _))

attribute [local irreducible] reducedTrivialObj reducedClass reducedLift

def descentInverse (θ : CentralAction D Y) (z : (reducedLift.{max u v,v} μ 0).obj D) : spaceObj ℂ Y ⟶ D :=
  (rightUnit (spaceObj ℂ Y)).inv ≫ tensorMor (reducedClass.{u,v} μ D z) (spaceObj ℂ Y) ≫
    descentKKClass.{u,v} μ D Y θ

def DescentAdditive : Prop :=
  ∀ (θ : CentralAction D Y) (z z' : (reducedLift.{max u v,v} μ 0).obj D),
    descentInverse.{u,v} μ D Y θ (z + z') = descentInverse.{u,v} μ D Y θ z + descentInverse.{u,v} μ D Y θ z'

def Intertwines (θ : CentralAction D Y) (θ' : CentralAction D' Y) (f : EquivHom D D') : Prop :=
  ∀ (h : C₀(Y,ℂ)) (d : D.alg.carrier), f.toHom ((θ.hom h).fst d) = (θ'.hom h).fst (f.toHom d)

def DescentNatural : Prop :=
  ∀ (θ : CentralAction D Y) (θ' : CentralAction D' Y) (f : EquivHom D D'),
    Intertwines D D' Y θ θ' f → ∀ z : (reducedLift.{max u v,v} μ 0).obj D,
      descentInverse.{u,v} μ D' Y θ' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) = descentInverse.{u,v} μ D Y θ z ≫ ofHom f

def DescentRestrict : Prop :=
  ∀ (h : Y ≤ W) (θ : CentralAction D Y) (θ' : CentralAction D W),
    (∀ (a : C₀(W,ℂ)), θ'.hom a = θ.hom ((restrict (𝕜 := ℂ) h).toHom a)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj D,
        descentInverse.{u,v} μ D W θ' z = ofHom (restrict (𝕜 := ℂ) h) ≫ descentInverse.{u,v} μ D Y θ z

theorem descentAdditive : DescentAdditive.{u,v} μ D Y := fun θ z z' =>
  (congrArg (fun c => descentOf c (descentKKClass.{u,v} μ D Y θ)) (reducedClass_add μ D z z')).trans
    (descentOf_add _ _ _)

theorem descentRestrict : DescentRestrict.{u,v} μ D Y W := fun h θ θ' hθ z =>
  descentOf_restrict (reducedClass.{u,v} μ D z) (restrict (𝕜 := ℂ) h) (descentKKClass.{u,v} μ D Y θ)
    (descentKKClass.{u,v} μ D W θ') (descentKKClass_restrict μ D Y W θ θ' h hθ)

end Bost.Criterion.Gamma

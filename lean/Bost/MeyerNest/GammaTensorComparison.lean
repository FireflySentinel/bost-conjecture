module

public import Bost.KK.Orbit.ProperSourceDirac
public import Bost.KK.InductionTensorIso
public import Bost.MeyerNest.ClosedInductionFunctor
public import Bost.MeyerNest.KKCone.Restriction
public import Bost.Criterion.Naturality
public import Bost.TopSide.Cocompact
public import Bost.MeyerNest.InducedTensorNatural

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.KK.Orbit Bost.Analytic Bost.Statement Bost.Criterion.Haar
open Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

section Induced

variable (K : Subgroup G) [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

variable (B : Obj.{max u v} ℂ K)

attribute [local instance] inducedTensorRestrictPreservesStar inducedTensorEvaluationCStar
attribute [local irreducible] spatialAmbientCStar inducedTensorRawHom inducedTensorEquivHom minimalAction

def resHom {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') : EquivHom (A.res K) (A'.res K) :=
  g.pullback K.subtype continuous_subtype_val

def naturalLeft {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') :=
  (Obj.tensorRightHom (B.ind K) g).comp (inducedTensorEquivHom K A' B)

def naturalInduced {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') :=
  ClosedInduction.indHom K (Obj.tensorRightHom B (resHom K g))

def naturalRight {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') :=
  (inducedTensorEquivHom K A B).comp (naturalInduced K B g)

theorem inducedTensorEquivHom_natural {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') :
    naturalLeft K B g = naturalRight K B g := by
  delta naturalLeft naturalRight naturalInduced
  refine inducedTensor_natural_of_elementary K A A' B ((A.res K).tensor B) ((A'.res K).tensor B)
    (inducedTensorEquivHom K A B) (inducedTensorEquivHom K A' B)
    (fun a b => inducedTensorShrinkUp K A B (minimalElementary a b))
    (fun a b => inducedTensorShrinkUp K A' B (minimalElementary a b))
    (inducedTensorEquivHom_elementary K A B) (inducedTensorEquivHom_elementary K A' B) g
    (Obj.tensorRightHom B (resHom K g))
    ?_
  intro a b
  exact External.tensorMap_elem g.toHom (NonUnitalStarAlgHom.id ℂ B.alg.carrier) a b

def unitRight :=
  (Obj.unitTensorOut (B.ind K)).comp (ClosedInduction.indHom K (Obj.unitTensorIn B))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem unit_elementary (a : CUnit.{max u v}) (b : B.alg.carrier) :
    inducedTensorShrinkUp K Obj.unit B (minimalElementary a b) =
      (Obj.unitTensorIn B).toHom (a.down • b) := by
  have h : minimalElementary a b = minimalElementary (1 : CUnit.{max u v}) (a.down • b) := by
    have ha : a = a.down • (1 : CUnit.{max u v}) := by
      apply ULift.ext
      change a.down = a.down * 1
      rw [mul_one]
    conv_lhs => rw [ha]
    exact Subtype.ext ((spatialElementary_smul_left _ _ _).trans
      (spatialElementary_smul_right _ _ _).symm)
  exact congrArg (fun w => (shrinkUp w : External.Tensor CUnit.{max u v} B.alg.carrier)) h

theorem inducedTensorEquivHom_unit :
    inducedTensorEquivHom K (Obj.unit : Obj.{max u v} ℂ G) B = unitRight K B :=
  inducedTensor_unit_of_elementary K B (((Obj.unit : Obj.{max u v} ℂ G).res K).tensor B)
    (inducedTensorEquivHom K Obj.unit B)
    (fun a b => inducedTensorShrinkUp K Obj.unit B (minimalElementary a b))
    (inducedTensorEquivHom_elementary K Obj.unit B) (Obj.unitTensorIn B) (unit_elementary K B)

end Induced

end Bost.MeyerNest

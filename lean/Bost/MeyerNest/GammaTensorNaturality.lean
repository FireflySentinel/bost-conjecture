module

public import Bost.MeyerNest.GammaTensorComparison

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

def fixedFunctor [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ] :
    Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G :=
  KK.res K ⋙ tensorRight B ⋙ ClosedInduction.indFunctor K μ

def inducedTensorComparison [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]
    (A : Obj.{max u v} ℂ G) : (tensorRight (B.ind K)).obj A ⟶ (fixedFunctor K B μ).obj A :=
  ofHom (inducedTensorEquivHom K A B)

attribute [local irreducible] Obj.pullback Obj.tensor in
theorem inducedTensorComparison_natural [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsHaarMeasure μ] {A A' : Obj.{max u v} ℂ G} (g : EquivHom A A') :
    (tensorRight (B.ind K)).map (ofHom g) ≫ inducedTensorComparison K B μ A' =
      inducedTensorComparison K B μ A ≫ (fixedFunctor K B μ).map (ofHom g) := by
  have h₁ : (tensorRight (B.ind K)).map (ofHom g) = ofHom (Obj.tensorRightHom (B.ind K) g) :=
    tensorRight_map_hom _ _
  have h₂ : (KK.res K).map (ofHom g) = ofHom (resHom K g) := MeyerNest.KKCone.res_ofHom _ _
  have h₃ : (tensorRight B).map (ofHom (resHom K g)) = ofHom (Obj.tensorRightHom B (resHom K g)) :=
    tensorRight_map_hom B (resHom K g)
  have h₄ : (ClosedInduction.indFunctor K μ).map (ofHom (Obj.tensorRightHom B (resHom K g))) =
      ofHom (ClosedInduction.indHom K (Obj.tensorRightHom B (resHom K g))) :=
    ClosedInduction.indFunctor_ofHom K μ (Obj.tensorRightHom B (resHom K g))
  have h₄' : ofHom (ClosedInduction.indHom K (Obj.tensorRightHom B (resHom K g))) =
      ofHom (naturalInduced K B g) := rfl
  have h₅ : (ClosedInduction.indFunctor K μ).map ((tensorRight B).map ((KK.res K).map (ofHom g))) =
      ofHom (naturalInduced K B g) :=
    (congrArg (ClosedInduction.indFunctor K μ).map ((congrArg (tensorRight B).map h₂).trans h₃)).trans
      (h₄.trans h₄')
  exact (congrArg (· ≫ ofHom (inducedTensorEquivHom K A' B)) h₁).trans
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom (inducedTensorEquivHom_natural K B g)).trans
      ((ofHom_comp _ _).trans (congrArg (ofHom (inducedTensorEquivHom K A B) ≫ ·) h₅).symm)))

end Induced

end Bost.MeyerNest

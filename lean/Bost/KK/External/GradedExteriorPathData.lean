module

public import Bost.KK.External.GradedQuotientTransport
public import Bost.KK.External.GradedTensorExterior
public import Bost.KK.External.ExteriorHomotopy

@[expose] public noncomputable section

open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open scoped unitInterval

namespace Bost.KK.External

universe u v

section PathGrade

variable {G : Type v} [Group G] {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    {ν : IsometricAction ℂ G N} (κ : CoefficientGrading ν)

theorem tensorPathEval_grade (t : I) (z : MinimalTensor C(I,B) N) :
    tensorPathEval t (minimalTensorGrade κ C(I,B) z) = minimalTensorGrade κ B (tensorPathEval t z) := by
  change ((minimalMapBoth (evalHom t) (NonUnitalStarAlgHom.id ℂ N)).comp
      (minimalMapBoth (NonUnitalStarAlgHom.id ℂ C(I,B)) κ.grade)) z =
    ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ B) κ.grade).comp
      (minimalMapBoth (evalHom t) (NonUnitalStarAlgHom.id ℂ N))) z
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp]
  rfl

end PathGrade

section GradedPath

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar] (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  (κ : CoefficientGrading ν)

local instance gradedExteriorPathSep : SeparableSpace C(I,B) := separableSpace_pathCoefficients
local notation "PathCoeff" => C(I,MinimalTensor B N)
local instance gradedExteriorPathCoeffSep : SeparableSpace (PathCoeff) := separableSpace_pathCoefficients
local instance gradedExteriorPathOrder : PartialOrder (PathCoeff) := CStarAlgebra.spectralOrder _
local instance gradedExteriorPathStarOrder : StarOrderedRing (PathCoeff) := CStarAlgebra.spectralOrderedRing _
local notation "κA" => minimalCoefficientGrading κ α
local notation "κB" => minimalCoefficientGrading κ β
local notation "κP" => minimalCoefficientGrading κ (sectionAction (J := I) β)
local notation "κQ" => CoefficientGrading.sectionGrading (J := I) (minimalCoefficientGrading κ β)
local notation "qPath" => tensorPathHom (B := B) (N := N)
local notation "hPath" => tensorPathHom_surjective (B := B) (N := N)
local notation "hEquiv" => tensorPathHom_equivariant β ν

omit [SeparableSpace B] [SeparableSpace N] [ν.StronglyContinuous] [TopologicalSpace G] in
theorem tensorPathHom_grade (z : MinimalTensor C(I,B) N) :
    qPath ((κP).grade z) = (κQ).grade (qPath z) :=
  ContinuousMap.ext fun t => tensorPathEval_grade κ t z

variable (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)

abbrev exteriorTransport : GradingTransport (c.exterior ν) (κA) (κB) :=
  TensorModel.exteriorGradingTransport c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) c.E) κ

def gradedExterior : GradedKasparovCycle (κA) (κB) :=
  gradedExteriorCycle (c.exterior ν) (κA) (κB) (exteriorTransport ν κ c)

variable (p : ContinuousKasparovCycle.{v,0,u,u,u} α (sectionAction (J := I) β))

local notation "P₁" => p.exterior ν
local notation "jP" => TensorModel.exteriorGradingTransport p (Linking.operatorEmbedding (N := N) p.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) p.E) κ

abbrev exteriorPathTransport :=
  CoefficientQuotient.quotientGradingTransport (P₁) (κA) (κP) (κQ) (jP) qPath hPath hEquiv
    (tensorPathHom_grade ν κ (β := β))

def gradedExteriorPath : GradedKasparovCycle (κA) (κQ) :=
  gradedExteriorCycle (exteriorPath ν p) (κA) (κQ) (exteriorPathTransport ν κ p)

end GradedPath

end Bost.KK.External

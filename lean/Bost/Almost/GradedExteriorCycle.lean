module

public import Bost.Almost.GradedExteriorCycleOn
public import Bost.Almost.GradedExteriorModule

@[expose] public section

noncomputable section
open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.GradedExterior

open TensorModel

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  (c : GradedKasparovCycle.{u} κA κB)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local instance exteriorCycleOrder1 : PartialOrder (MinimalTensor B N) := CStarAlgebra.spectralOrder _
local instance exteriorCycleStarOrder1 : StarOrderedRing (MinimalTensor B N) := CStarAlgebra.spectralOrderedRing _

abbrev exteriorRep := Embedded.exteriorRep c (Linking.operatorEmbedding (N := N) c.E.hilbert)

abbrev exteriorRepCLM := Embedded.exteriorRepCLM c (Linking.operatorEmbedding (N := N) c.E.hilbert)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_tmul (a : A) (d n : N) (v : c.E.hilbert.V) :
    (exteriorRep c (N := N)) (minimalElementary a d) (tmul (Linking.embedding (N := N) c.E.hilbert) v n) =
      tmul (Linking.embedding (N := N) c.E.hilbert) (c.representation a v) (d*n) :=
  Embedded.exteriorRep_tmul c (Linking.operatorEmbedding (N := N) c.E.hilbert) a d n v

def exterior : GradedKasparovCycle (leftCoefficientGrading ν (κ := κA))
    (leftCoefficientGrading ν (κ := κB)) :=
  Embedded.exterior c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) c.E) (gradingEmbedding c.moduleGrading)

theorem exterior_operator_orbit
    (h : Continuous fun g : G => c.E.translate g c.operator) :
    Continuous fun g : G => (exterior c ν).E.translate g (exterior c ν).operator :=
  Embedded.exterior_operator_orbit c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) c.E) (gradingEmbedding c.moduleGrading) h

theorem exterior_operator_selfAdjoint (h : star c.operator = c.operator) :
    star (exterior c ν).operator = (exterior c ν).operator :=
  Embedded.exterior_operator_selfAdjoint c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) c.E) (gradingEmbedding c.moduleGrading) h

end Bost.KK.External.GradedExterior

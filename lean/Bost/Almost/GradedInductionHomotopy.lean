module

public import Bost.Almost.GradedInductionFiber
public import Bost.KK.External.GradedExteriorHomotopy

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval BoundedContinuousFunction

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

namespace Bost.Lafforgue.Dirac

section ExteriorInduction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
  {A B N : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N]
  {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
  (ν : IsometricAction ℂ K N) [ν.PreservesStar] [ν.StronglyContinuous] (κ : CoefficientGrading ν)
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

def inducedGradedExterior (c : ContinuousKasparovCycle.{0,0,0,0,0} α β) :
    GradedKasparovCycle (inducedCoefficientGrading K (minimalCoefficientGrading κ α))
      (inducedCoefficientGrading K (minimalCoefficientGrading κ β)) :=
  gradedInducedCycle K μ hK P (minimalCoefficientGrading κ α) (minimalCoefficientGrading κ β)
    (c.exterior ν) (exteriorTransport ν κ c)

def inducedGradedExteriorHomotopy {c d : ContinuousKasparovCycle.{0,0,0,0,0} α β}
    (h : ContinuousKasparovHomotopy c d) :
    GradedKasparovHomotopy (inducedGradedExterior K ν κ μ hK P c) (inducedGradedExterior K ν κ μ hK P d) :=
  gradedInducedHomotopy K μ hK P (minimalCoefficientGrading κ α) (minimalCoefficientGrading κ β)
    (exteriorTransport ν κ c) (exteriorTransport ν κ d)
    ⟨exteriorPath ν h.pathCycle,exteriorFibreEvaluation ν h.pathCycle 0 h.start,exteriorFibreEvaluation ν h.pathCycle 1 h.finish⟩
    (exteriorPathTransport ν κ h.pathCycle)
    (exteriorFibreEvaluation_transport ν κ c h.pathCycle 0 h.start)
    (exteriorFibreEvaluation_transport ν κ d h.pathCycle 1 h.finish)

theorem inducedGradedExterior_classRel {c d : ContinuousKasparovCycle.{0,0,0,0,0} α β}
    (h : (Quotient.mk (continuousKasparovHomotopySetoid α β) c : ContinuousKasparovHomotopyClasses α β) = Quotient.mk _ d) :
    GradedClassRel (inducedGradedExterior K ν κ μ hK P c) (inducedGradedExterior K ν κ μ hK P d) := by
  have hr := Quotient.exact h
  clear h
  change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at hr
  induction hr with
  | rel c d h => exact Relation.EqvGen.rel _ _ ⟨inducedGradedExteriorHomotopy K ν κ μ hK P h.some⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end ExteriorInduction

end Bost.Lafforgue.Dirac

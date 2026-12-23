module

public import Bost.Almost.InducedHomotopy
public import Bost.Almost.InducedSelfAdjointEvaluation
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K]
    {A B : Type (max u v)} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)


def inducedNormalizedCycle (c : ContinuousKasparovCycle.{v,0,max u v,max u v,max u v} α β) :
    ContinuousKasparovCycle.{v,0,max u v,max u v,max u v} (inducedAction K α) (inducedAction K β) :=
  inducedCycle K c.localSelfAdjointCycle μ hK P c.localSelfAdjointCycle_selfAdjoint

def inducedNormalizedHomotopy {c d : ContinuousKasparovCycle.{v,0,max u v,max u v,max u v} α β}
    (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (inducedNormalizedCycle K μ hK P c) (inducedNormalizedCycle K μ hK P d) :=
  inducedSelfAdjointHomotopy K μ hK P h.localSelfAdjointHomotopy c.localSelfAdjointCycle_selfAdjoint
    d.localSelfAdjointCycle_selfAdjoint h.pathCycle.localSelfAdjointCycle_selfAdjoint

def inducedClass : ContinuousKasparovHomotopyClasses.{0,v,max u v,max u v,max u v} α β →
    ContinuousKasparovHomotopyClasses.{0,v,max u v,max u v,max u v} (inducedAction K α) (inducedAction K β) :=
  Quotient.map (inducedNormalizedCycle K μ hK P) (fun c d h => by
    change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at h
    induction h with
    | rel c d h => exact Relation.EqvGen.rel _ _ ⟨inducedNormalizedHomotopy K μ hK P h.some⟩
    | refl c => exact Relation.EqvGen.refl _
    | symm c d h ih => exact Relation.EqvGen.symm _ _ ih
    | trans c d e h₁ h₂ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂)

end Bost.Lafforgue.Dirac

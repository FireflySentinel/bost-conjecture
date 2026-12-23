module

public import Bost.Almost.GradedInductionCycle
public import Bost.KK.External.GradedExteriorHomotopy

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval BoundedContinuousFunction

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

namespace Bost.Lafforgue.Dirac

universe u

section GradedInduction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
  {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [SeparableSpace B]
  {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)
  (κA : CoefficientGrading α) (κB : CoefficientGrading β)

local instance : StarRing C(I,Induced K β) := { ContinuousMap.starAddMonoid, ContinuousMap.starMul with }

variable (c : ContinuousKasparovCycle.{0,0,u,u,u} α β) (j : GradingTransport c κA κB)

local notation "κI" => inducedCoefficientGrading K κA
local notation "κJ" => inducedCoefficientGrading K κB

variable (z : ContinuousKasparovCycle.{0,0,u,u,u} α (sectionAction (J := I) β))
  (jz : GradingTransport z κA (κB.sectionGrading (J := I)))

local notation "zSA" => z.localSelfAdjointCycle
local notation "Q" => inducedPathCycle K μ hK P (zSA) z.localSelfAdjointCycle_selfAdjoint

variable (t : I) (ev : KasparovFiberEvaluation z.toKasparovCycle t c.toKasparovCycle)
  (hev : ∀ x, ev.map (jz.J x) = j.J (ev.map x))

local notation "eI" => inducedFibreEvaluation K μ hK P z.localSelfAdjointCycle_selfAdjoint c.localSelfAdjointCycle_selfAdjoint ev.selfAdjointEvaluation

include hev in
theorem gradedInducedFiber_transport (x : (Q).E.hilbert.V) :
    (eI).map ((gradedInducedPathTransport K μ hK P κA κB z jz).J x) =
      (gradedInducedTransport K μ hK P κA κB c j).J ((eI).map x) :=
  Subtype.ext (BoundedContinuousFunction.ext fun g => hev (x.val g))

def gradedInducedFiberEvaluation :
    GradedFiberEvaluation (gradedInducedPathCycle K μ hK P κA κB z jz) t
      (gradedInducedCycle K μ hK P κA κB c j) :=
  GradingTransport.fiberEvaluation (κI) (κJ) (gradedInducedPathTransport K μ hK P κA κB z jz)
    (gradedInducedTransport K μ hK P κA κB c j) t (eI)
    (gradedInducedFiber_transport K μ hK P κA κB c j z jz t ev hev)

def gradedInducedHomotopy
    {c d : ContinuousKasparovCycle.{0,0,u,u,u} α β} (jc : GradingTransport c κA κB) (jd : GradingTransport d κA κB)
    (h : ContinuousKasparovHomotopy c d) (jp : GradingTransport h.pathCycle κA (κB.sectionGrading (J := I)))
    (h₀ : ∀ x, h.start.map (jp.J x) = jc.J (h.start.map x))
    (h₁ : ∀ x, h.finish.map (jp.J x) = jd.J (h.finish.map x)) :
    GradedKasparovHomotopy (gradedInducedCycle K μ hK P κA κB c jc) (gradedInducedCycle K μ hK P κA κB d jd) where
  pathCycle := gradedInducedPathCycle K μ hK P κA κB h.pathCycle jp
  start := gradedInducedFiberEvaluation K μ hK P κA κB c jc h.pathCycle jp 0 h.start h₀
  finish := gradedInducedFiberEvaluation K μ hK P κA κB d jd h.pathCycle jp 1 h.finish h₁

end GradedInduction

end Bost.Lafforgue.Dirac

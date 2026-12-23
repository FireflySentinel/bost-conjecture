module

public import Bost.Almost.GradedInductionTransport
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

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace K] [BorelSpace K]
  [SeparableSpace B] [α.PreservesStar] in
theorem inducedPathCoefficientEquiv_grade (b : Induced K (sectionAction (J := I) β)) :
    (Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K).toLinearIsometryEquiv ((inducedCoefficientGrading K (κB.sectionGrading (J := I))).grade b) =
      ((inducedCoefficientGrading K κB).sectionGrading (J := I)).grade ((Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K).toLinearIsometryEquiv b) :=
  ContinuousMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

variable (c : ContinuousKasparovCycle.{0,0,u,u,u} α β) (j : GradingTransport c κA κB)

local notation "κI" => inducedCoefficientGrading K κA
local notation "κJ" => inducedCoefficientGrading K κB
local notation "cSA" => c.localSelfAdjointCycle

abbrev gradedInducedOrdinary :=
  inducedCycle K (cSA) μ hK P c.localSelfAdjointCycle_selfAdjoint

def gradedInducedTransport :
    GradingTransport (gradedInducedOrdinary K μ hK P c) (κI) (κJ) :=
  inducedGradingTransport K (cSA) κA κB j.localSelfAdjoint μ hK P c.localSelfAdjointCycle_selfAdjoint

def gradedInducedCycle : GradedKasparovCycle (κI) (κJ) :=
  gradedExteriorCycle (gradedInducedOrdinary K μ hK P c) (κI) (κJ)
    (gradedInducedTransport K μ hK P κA κB c j)

variable (z : ContinuousKasparovCycle.{0,0,u,u,u} α (sectionAction (J := I) β))
  (jz : GradingTransport z κA (κB.sectionGrading (J := I)))

local notation "zSA" => z.localSelfAdjointCycle
local notation "Q" => inducedPathCycle K μ hK P (zSA) z.localSelfAdjointCycle_selfAdjoint

def gradedInducedPathTransport :
    GradingTransport (Q) (κI) ((κJ).sectionGrading (J := I)) := by
  have he : ∀ (g : G) (b : Induced K (sectionAction (J := I) β)),
      (Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K).toLinearIsometryEquiv
        (Bost.Lafforgue.Dirac.inducedAction K (sectionAction (J := I) β) g b) =
      sectionAction (J := I) (Bost.Lafforgue.Dirac.inducedAction K β) g
        ((Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K).toLinearIsometryEquiv b) :=
    Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv_equivariant K
  have j₀ : GradingTransport (inducedCycle K (zSA) μ hK P z.localSelfAdjointCycle_selfAdjoint) (κI)
      (inducedCoefficientGrading K (κB.sectionGrading (J := I))) :=
    inducedGradingTransport K (zSA) κA (κB.sectionGrading (J := I)) jz.localSelfAdjoint μ hK P
      z.localSelfAdjointCycle_selfAdjoint
  have j₁ : GradingTransport ((inducedCycle K (zSA) μ hK P z.localSelfAdjointCycle_selfAdjoint).changeCoefficients
      (Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K) he) (κI) ((κJ).sectionGrading (J := I)) :=
    GradingTransport.changeRightCoefficients (j := j₀) (κD := (κJ).sectionGrading (J := I))
      (Bost.Lafforgue.Dirac.inducedPathCoefficientEquiv K) he (inducedPathCoefficientEquiv_grade K κB)
  delta inducedPathCycle
  exact j₁

def gradedInducedPathCycle : GradedKasparovCycle (κI) ((κJ).sectionGrading (J := I)) :=
  gradedExteriorCycle (Q) (κI) ((κJ).sectionGrading (J := I))
    (gradedInducedPathTransport K μ hK P κA κB z jz)

end GradedInduction

end Bost.Lafforgue.Dirac

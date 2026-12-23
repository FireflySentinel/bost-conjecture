module

public import Bost.MeyerNest.CliffordHilbertGrading

@[expose] public noncomputable section

open CategoryTheory MeasureTheory ContinuousLinearMap Bost.Analytic Bost.KK
open scoped ENNReal ZeroAtInfty

namespace Bost.Analytic

section

variable {G H A B : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ H A} {β : IsometricAction ℂ H B}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}

theorem GradedKasparovCycle.pullbackGroup_operator_selfAdjoint (c : GradedKasparovCycle κA κB)
    (q : G →* H) (hq : Continuous q) (h : star c.operator = c.operator) :
    star (c.pullbackGroup q hq).operator = (c.pullbackGroup q hq).operator := h

theorem GradedKasparovCycle.pullbackGroup_translateMap_operator (c : GradedKasparovCycle κA κB)
    (q : G →* H) (hq : Continuous q) (g : G)
    (h : c.E.translateMap (q g) c.operator.val = c.operator.val) :
    (c.pullbackGroup q hq).E.translateMap g (c.pullbackGroup q hq).operator.val =
      (c.pullbackGroup q hq).operator.val :=
  (c.E.pullbackGroupAs_translateMap q _ (fun _ _ => rfl) g _).trans h

end

end Bost.Analytic

namespace Bost.Lafforgue.Chart

open Dirac MeyerNest

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q G : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [IsTopologicalGroup Q] [LocallyCompactSpace Q] [Group G] [TopologicalSpace G] (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local notation "L2" => Lp (Lam V) 2 C.vol
local instance cliffordPullbackExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordPullbackInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordPullbackComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem cliffordDirac_operator_val {s : ℝ} (hs : C.region s 2) :
    (C.cliffordDirac hs).operator.val = btr (C.unweightedDirac_selfAdjoint hs) := by
  delta cliffordDirac cliffordDiracCycleCore gradedScalarFredholmCycleGroupInvariant
    gradedScalarFredholmCycle
  exact Eq.refl (btr (C.unweightedDirac_selfAdjoint hs))

theorem cliffordDirac_representation {s : ℝ} (hs : C.region s 2) (f : CS) :
    (C.cliffordDirac hs).representation f = C.cliffordMultiply f := by
  delta cliffordDirac cliffordDiracCycleCore gradedScalarFredholmCycleGroupInvariant
    gradedScalarFredholmCycle cliffordRepresentation pointFieldHom
  exact Eq.refl (C.cliffordMultiply f)

attribute [local irreducible] Dirac.btr in
theorem cliffordDirac_translate {s : ℝ} (hs : C.region s 2) (g : Q) :
    (C.cliffordDirac hs).E.translateMap g (C.cliffordDirac hs).operator.val =
      (C.cliffordDirac hs).operator.val := by
  delta cliffordDirac cliffordDiracCycleCore gradedScalarFredholmCycleGroupInvariant
    gradedScalarFredholmCycle
  exact (scalarFredholmTranslate_eq _ _ _ g _).trans (C.unweightedBtr_equivariant hs g)

theorem cliffordDirac_operator_selfAdjoint {s : ℝ} (hs : C.region s 2) :
    star (C.cliffordDirac hs).operator = (C.cliffordDirac hs).operator := by
  apply Subtype.ext
  exact (scalarAdjointableOperator_star _).trans
    (isSelfAdjoint_btr (C.unweightedDirac_selfAdjoint hs)).star_eq

variable (q : G →* Q) (hq : Continuous q)

theorem pulledCliffordDirac_selfAdjoint {s : ℝ} (hs : C.region s 2) :
    star (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).operator =
      (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).operator :=
  (C.cliffordDirac hs).pullbackGroup_operator_selfAdjoint q hq
    (C.cliffordDirac_operator_selfAdjoint hs)

theorem pulledCliffordDirac_equivariant {s : ℝ} (hs : C.region s 2) (g : G) :
    (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).E.translateMap g
        (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).operator.val =
      (Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq).operator.val :=
  (C.cliffordDirac hs).pullbackGroup_translateMap_operator q hq g
    (C.cliffordDirac_translate hs (q g))

end Bost.Lafforgue.Chart

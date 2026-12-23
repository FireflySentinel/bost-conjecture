module

public import Bost.Almost.DeRhamCorrectedCycleDStep

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)

local instance : CompleteSpace (C.Edom t p) := (C.testGraph t p).isClosed_topologicalClosure.completeSpace_coe

local notation "X" => C.Edom t p
local notation "Y" => C.wLp t p
local notation "d" => C.deRhamRightGraphDifferential (s := t) (p := p)
local notation "W" => C.rhoWedgeGraph (t := t) (p := p)
local notation "w" => C.rhoWedgeOp t p
local notation "K" => C.localKGraph (s := t) hp
local notation "k" => C.KOp (s := t) hp

include hp₁ in
theorem correctionStep_identity (j : ℕ) :
    C.correctionStepD (t := t) (p := p) a n (j+1)*(C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val =
      (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val*C.correctionStepD (t := t) (p := p) a n j+C.correctionStepB (t := t) (p := p) hp a n j := by
  exact differential_step_of_eq
    (C.correctionStepD (t := t) (p := p) a n j) (C.correctionStepD (t := t) (p := p) a n (j+1)) (((a/n:ℝ):ℂ) • W) K
    (C.correctionStepM (t := t) (p := p) hp a n j) (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val (C.correctionStepB (t := t) (p := p) hp a n j)
    (@differentialStepUnit_val (X →L[ℂ] X) _ (@correction_graph_clmComplete X _ _ _) _ _ hG) (C.correctionStepD_succ (t := t) (p := p) a n j) rfl
    (C.correctionStepD_square (t := t) (p := p) hp₁ hp a n j) (C.correctionStepD_square (t := t) (p := p) hp₁ hp a n (j+1)) rfl

include hp₁ in
theorem deRhamCorrectedD_eq (hn : n ≠ 0) :
    C.deRhamCorrectedD (t := t) (p := p) hp a n hG =
      d + (C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG)⁻¹.val*
        differentialRemainder (fun _ => (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val) (C.correctionStepB (t := t) (p := p) hp a n) n := by
  have h := differential_transport_units (C.correctionStepD (t := t) (p := p) a n) (C.correctionStepB (t := t) (p := p) hp a n)
    (fun _ => C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG) (C.correctionStep_identity (t := t) (p := p) hp₁ hp a n hG) n
  exact correctedD_transport_eq
    (C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG)
    (differentialRemainder (fun _ => (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val) (C.correctionStepB (t := t) (p := p) hp a n) n)
    (C.correctionStepD_last (t := t) (p := p) hp₁ hp a n hn) (C.correctionStepD_zero (t := t) (p := p) a n) h


end Chart

end Bost.Lafforgue

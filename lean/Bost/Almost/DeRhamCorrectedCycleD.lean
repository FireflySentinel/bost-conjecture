module

public import Bost.Almost.DeRhamCorrectedCycleDCore
public import Bost.Almost.DeRhamCorrectedCycleDCoords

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
theorem deRhamCorrectedD_first (hn : n ≠ 0) (x : X) :
    (C.deRhamCorrectedD (t := t) (p := p) hp a n hG x).val.1 = x.val.2 + C.deRhamCorrectedT (t := t) (p := p) hp a n hA x.val.1 := by
  let R := differentialRemainder (fun _ => (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val)
    (C.correctionStepB (t := t) (p := p) hp a n) n
  let S := (C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG)⁻¹.val
  let U := (C.deRhamCorrectionAmbient (t := t) (p := p) hp a n hA)⁻¹.val
  have h : (C.deRhamCorrectedD hp a n hG x).val.1 = x.val.2+(S (R x)).val.1 :=
    congrArg (fun T : X →L[ℂ] X => (T x).val.1) (C.deRhamCorrectedD_eq (t := t) (p := p) hp₁ hp a n hG hn)
  exact h.trans (congrArg (fun u : Y => x.val.2+u)
    ((C.deRhamCorrection_inv_first (t := t) (p := p) hp a n hG hA (R x)).trans
      (congrArg U (C.deRhamCorrectedRemainder_first (t := t) (p := p) hp a n hG hA n x))))

end Chart

end Bost.Lafforgue

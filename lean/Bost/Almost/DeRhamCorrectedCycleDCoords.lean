module

public import Bost.Almost.DeRhamCorrectedCycleDBasic

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem correctionStepM_first_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : Y → X × X) (D K : Y → Y) (w k E : X →L[ℂ] X) (c : ℂ)
    (hD : ∀ x, (F (D x)).1 = (F x).2+c • w (F x).1)
    (hK : ∀ x, F (K x) = (k (F x).1,(F x).1-E (F x).1-k (F x).2)) (x : Y) :
    (F x).1-((F (D (K x))).1+(F (K (D x))).1) = E (F x).1-c • (w (k (F x).1)+k (w (F x).1)) := by
  simp only [hD,hK,map_add,map_smul,smul_add]
  abel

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


theorem correctionStepD_first (j : ℕ) (x : X) :
    (C.correctionStepD (t := t) (p := p) a n j x).val.1 = x.val.2 + (((j:ℝ)*(a/n):ℝ):ℂ) • w x.val.1 :=
  congrArg (fun u : Y => x.val.2+(((j:ℝ)*(a/n):ℝ):ℂ) • u) (C.rhoWedgeGraph_first (t := t) (p := p) x)

theorem correctionStepM_first (j : ℕ) (x : X) :
    (C.correctionStepM (t := t) (p := p) hp a n j x).val.1 = C.correctionStepAmbientM (t := t) (p := p) hp a n j x.val.1 :=
  correctionStepM_first_aux (fun x : X => x.val) (C.correctionStepD (t := t) (p := p) a n j) K w k (C.EOp (s := t) hp)
    (((j:ℝ)*(a/n):ℝ):ℂ) (C.correctionStepD_first (t := t) (p := p) a n j) (C.localKGraph_val hp) x

theorem correctionStepB_first (j : ℕ) (x : X) :
    (C.correctionStepB (t := t) (p := p) hp a n j x).val.1 = C.correctionStepAmbientB (t := t) (p := p) hp a n j x.val.1 :=
  (congrArg (fun u : Y => ((a/n:ℝ):ℂ) • u) (C.rhoWedgeGraph_first (t := t) (p := p) (C.correctionStepM hp a n j x))).trans
    (congrArg (fun u : Y => ((a/n:ℝ):ℂ) • w u) (C.correctionStepM_first (t := t) (p := p) hp a n j x))

theorem deRhamCorrectedRemainder_first (j : ℕ) (x : X) :
    (differentialRemainder (fun _ => (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val) (C.correctionStepB (t := t) (p := p) hp a n) j x).val.1 =
    differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) hA).val) (C.correctionStepAmbientB (t := t) (p := p) hp a n) j x.val.1 :=
  remainder_intertwine ((ContinuousLinearMap.fst ℂ _ _).comp (C.Edom t p).subtypeL)
    (fun _ => (C.deRhamCorrectionGraphStep (t := t) (p := p) hp (a/n) hG).val) (C.correctionStepB (t := t) (p := p) hp a n)
    (fun _ => (C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) hA).val) (C.correctionStepAmbientB (t := t) (p := p) hp a n)
    (fun _ => C.deRhamCorrectionStep_first (t := t) (p := p) hp (a/n) hG hA) (C.correctionStepB_first (t := t) (p := p) hp a n) j x

theorem deRhamCorrection_inv_first (x : X) :
    ((C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG)⁻¹.val x).val.1 = (C.deRhamCorrectionAmbient (t := t) (p := p) hp a n hA)⁻¹.val x.val.1 :=
  unitCLE_intertwine_inv ((ContinuousLinearMap.fst ℂ _ _).comp (C.Edom t p).subtypeL)
    _ _ (C.deRhamCorrection_first (t := t) (p := p) hp a n hG hA) x

end Chart

end Bost.Lafforgue

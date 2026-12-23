module

public import Bost.Almost.NormalizedPairCompactFamily

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (DL DR : NormalizedGraphData (E:=E) (G:=G))
    (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g ≤ r})
    (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

local notation "P" => normalizedInterpolationPair DL DR len hproper hD
local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "Q" t => hilbertPairWeight PL PR t
local notation "A" => InterpolationPair.covariance P
local notation "op" => normalizedFiberOperator DL DR len hproper hD
local notation "sec" => normalizedSectionOperator DL DR len hproper hD

variable (hW : Commute PL PR)
    (hF : ∀ t, star DL.F*(Q t)=(Q t)*DR.F)

def phaseFiberTranslate (t : I) (g : G) := op (DL.interpPhaseTranslateDefect (t,g)) (DR.interpPhaseTranslateDefect (t,g)) t

def phaseSectionTranslate (g : G) := ((A).sectionGroup (P).fieldPair).translate g (sec DL.F DR.F)-(sec DL.F DR.F)

theorem phaseFiberTranslate_eq (t : I) (g : G) : ((A).fiberGroup (P).fieldPair t).translate g (op DL.F DR.F t)-(op DL.F DR.F t)=phaseFiberTranslate DL DR len hproper hD t g := by
  rw [normalizedFiberOperator_translate,normalizedFiberOperator_sub]
  rfl

theorem phaseSectionTranslate_evaluates (g : G) :
    (P).fieldPair.Evaluates (phaseSectionTranslate DL DR len hproper hD g) (fun t => phaseFiberTranslate DL DR len hproper hD t g) := by
  have h := normalizedSectionOperator_evaluates DL DR len hproper hD DL.F DR.F
  exact ⟨fun y t => ((h.translate (A) g).sub h).left y t |>.trans (congrArg (fun T => T.1 ((P).fieldPair.L.evalSec t y)) (phaseFiberTranslate_eq DL DR len hproper hD t g)),
    fun x t => ((h.translate (A) g).sub h).right x t |>.trans (congrArg (fun T => T.2 ((P).fieldPair.R.evalSec t x)) (phaseFiberTranslate_eq DL DR len hproper hD t g))⟩

omit [IsTopologicalGroup G] in
theorem phaseTranslate_compatible (hD₀ : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1) (hF₀ : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F) (t : I) (g : G) :
    star (DL.interpPhaseTranslateDefect (t,g))*(Q t)=(Q t)*DR.interpPhaseTranslateDefect (t,g) := by
  let q := Q t
  let L := DL.interpolatedOp t g*DL.F*DL.interpolatedOp t g⁻¹
  let R := DR.interpolatedOp t g*DR.F*DR.interpolatedOp t g⁻¹
  change star (L-DL.F)*q=q*(R-DR.F)
  have hL : star L*q=q*R := normalizedWeight_translate_compatible DL DR hD₀ t g DL.F DR.F (hF₀ t)
  have h := hF₀ t
  change star DL.F*q=q*DR.F at h
  rw [star_sub,sub_mul,hL,h,← mul_sub]

theorem phaseSectionTranslate_compact (hW₀ : Commute PL PR) (hF₀ : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F) (g : G) : phaseSectionTranslate DL DR len hproper hD g ∈ (P).fieldPair.toBanachPair.compactOperators :=
  normalizedSectionOperator_compact DL DR len hproper hD hW₀ _ _
    (DL.interpPhaseTranslateDefect_continuous.comp (continuous_id.prodMk continuous_const))
    (DR.interpPhaseTranslateDefect_continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => DL.interpPhaseTranslateDefect_compact (t,g)) (fun t => DR.interpPhaseTranslateDefect_compact (t,g))
    (fun t => phaseTranslate_compatible DL DR hD hF₀ t g) _ (phaseSectionTranslate_evaluates DL DR len hproper hD g)

theorem phaseSectionTranslate_continuous : Continuous (phaseSectionTranslate DL DR len hproper hD) :=
  (P).sectionOperator_param_continuous (phaseSectionTranslate DL DR len hproper hD)
    (fun z => (Conj.map (DL.interpPhaseTranslateDefect z) : Conj E →L[ℂ] Conj E)) DR.interpPhaseTranslateDefect
    (phaseSectionTranslate_evaluates DL DR len hproper hD)
    (Conj.continuous_map_eq.comp DL.interpPhaseTranslateDefect_continuous) DR.interpPhaseTranslateDefect_continuous

theorem phaseFiberTranslate_continuous (t : I) : Continuous fun g => phaseFiberTranslate DL DR len hproper hD t g := by
  have hL : Continuous fun g : G => (Conj.map (DL.interpPhaseTranslateDefect (t,g)) : Conj E →L[ℂ] Conj E) :=
    Conj.continuous_map_eq.comp (DL.interpPhaseTranslateDefect_continuous.comp (continuous_const.prodMk continuous_id))
  have hR : Continuous fun g : G => DR.interpPhaseTranslateDefect (t,g) :=
    DR.interpPhaseTranslateDefect_continuous.comp (continuous_const.prodMk continuous_id)
  let k : ((P).ambientPair t).Operator →L[ℂ] ((P).fieldPair.fiberPair t).Operator := (P).pairOperatorAt t
  have h : Continuous fun g : G => k ((Conj.map (DL.interpPhaseTranslateDefect (t,g)) : Conj E →L[ℂ] Conj E),DR.interpPhaseTranslateDefect (t,g)) := k.continuous.comp (hL.prodMk hR)
  exact h

theorem phaseFiberTranslate_compact (hW₀ : Commute PL PR) (hF₀ : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F) (t : I) (g : G) : phaseFiberTranslate DL DR len hproper hD t g ∈ ((P).fieldPair.fiberPair t).compactOperators :=
  normalizedFiberOperator_compact DL DR len hproper hD _ _ t hW₀ (DL.interpPhaseTranslateDefect_compact (t,g))
     (DR.interpPhaseTranslateDefect_compact (t,g)) (phaseTranslate_compatible DL DR hD hF₀ t g)

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.GraphCorrectedEndpoint
public import Bost.Almost.GraphAmbientEndpoint
public import Bost.Almost.DeRhamHilbertGraphHomotopy

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval

namespace Bost.Lafforgue

theorem commute_of_one_add_commute {R : Type*} [Ring R] {a g : R} (h : Commute (1+a) g) : Commute a g := by
  have h' := h.sub_left (Commute.one_left g)
  rwa [add_sub_cancel_left] at h'

theorem defect_of_one_add {R F : Type*} [Ring R] [FunLike F R R] [AddMonoidHomClass F R R] (φ : F)
    {u a : R} (h : φ 1 = 1) (hu : u = 1+a) : φ a-a = φ u-u := by
  rw [hu,_root_.map_add,h]
  abel

theorem sub_one_of_one_add {R F : Type*} [Ring R] [FunLike F R R] [AddMonoidHomClass F R R] (φ : F)
    {u a : R} (h : φ 1 = 1) (hu : u = 1+a) : φ u-1 = φ a := by
  rw [hu,_root_.map_add,h]
  abel

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance graphStepExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance graphStepStar : (IsometricAction.trivial : IsometricAction ℂ Q ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance graphStepInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance graphStepComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local notation "E" => C.wLp 0 2
local notation "e" => C.zeroWeightedEquiv
local notation "A₀" => (((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp)
local notation "Γ" => C.deRhamParityOperator
local notation "U" => C.hilbertLinearRep

def hilbertCorrectionStep : L2→L[ℂ] L2 := C.hilbertOperatorTransport A₀

local notation "A" => C.hilbertCorrectionStep (s:=s) n

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_norm_le (T : E→L[ℂ] E) :
    ‖C.hilbertOperatorTransport T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖e (T ((e).symm x))‖≤‖T‖*‖x‖
  rw [(e).norm_map,← (e).symm.norm_map x]
  exact T.le_opNorm _

variable (hA : ‖((((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp))‖<1)

omit [IsTopologicalGroup Q] in
include hA in
theorem hilbertCorrectionStep_small : ‖A‖<1 :=
  (C.hilbertOperatorTransport_norm_le A₀).trans_lt hA

omit [IsTopologicalGroup Q] in
theorem hilbertOperatorTransport_one : C.hilbertOperatorTransport (1 : E→L[ℂ] E)=1 :=
  ContinuousLinearMap.ext fun x => (e).apply_symm_apply x

omit [IsTopologicalGroup Q] in
include hA in
theorem hilbertCorrectionStep_commute : Commute A Γ := by
  have h := C.correctionAmbientStep_even hp (s/n) hA
  rw [show (C.deRhamCorrectionAmbientStep (t:=0) hp (s/n) hA).val=1+A₀ from differentialStepUnit_val _ _ hA] at h
  exact renormConjugation_commute (e).toContinuousLinearEquiv (commute_of_one_add_commute h)

omit [IsTopologicalGroup Q] in
theorem correctionAmbientStep_defect_eq (g : Q) :
    C.chartConjugation (s:=0) (p:=2) g A₀-A₀ =
      C.chartConjugation (s:=0) (p:=2) g (C.deRhamCorrectionAmbientStep (t:=0) hp (s/n) hA).val-
        (C.deRhamCorrectionAmbientStep (t:=0) hp (s/n) hA).val := by
  exact defect_of_one_add _ (_root_.map_one _) (differentialStepUnit_val _ _ hA)

omit [IsTopologicalGroup Q] in
include hA in
theorem hilbertCorrectionStep_translate_compact (g : Q) : IsCompactOperator (Dirac.unitaryTranslateDefect U A g) := by
  apply C.hilbertOperatorTransport_defect_compact
  rw [C.correctionAmbientStep_defect_eq n hA g]
  exact C.correctionStep_groupCompact (s:=0) (p:=2) (by norm_num) hp g (s/n) hA

include hA in
theorem hilbertCorrectionStep_translate_continuous : Continuous (Dirac.unitaryTranslateDefect U A) := by
  apply C.hilbertOperatorTransport_defect_continuous
  let T := (C.deRhamCorrectionAmbientStep (t:=0) hp (s/n) hA).val
  have hc := C.correctionStep_groupContinuous (s:=0) (p:=2) hp (s/n) hA
  refine (hc.sub continuous_const : Continuous fun g => C.chartConjugation (s:=0) (p:=2) g T-(1:E→L[ℂ] E)).congr ?_
  intro g
  exact sub_one_of_one_add _ (_root_.map_one _) (differentialStepUnit_val _ _ hA)

end Bost.Lafforgue.Chart

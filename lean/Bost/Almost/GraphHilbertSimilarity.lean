module

public import Bost.Almost.GraphHilbertStep
public import Bost.Almost.GraphHilbertAmbient
public import Bost.Almost.GraphHilbertHodge
public import Bost.Almost.GraphCorrectedEndpoint
public import Bost.Almost.GraphAmbientEndpoint
public import Bost.Almost.DeRhamHilbertGraphHomotopy

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance graphSimExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance graphSimStar : (IsometricAction.trivial : IsometricAction ℂ Q ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local instance graphSimUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance graphSimInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance graphSimComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local notation "E" => C.wLp 0 2
local notation "e" => C.zeroWeightedEquiv
local notation "A₀" => (((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp)
local notation "Γ" => C.deRhamParityOperator
local notation "U" => C.hilbertLinearRep

local notation "A" => C.hilbertCorrectionStep (s:=s) n

variable (hA : ‖((((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp))‖<1)

local notation "S" => C.correctedHilbertAmbient n hA
local notation "hsmall" => C.hilbertCorrectionStep_small n hA

variable (hs : C.region s 2)
    (hG : ‖((s/n:ℝ):ℂ) • C.rhoWedgeGraph (t:=0) (p:=2)*C.localKGraph (s:=0) hp‖<1)
    (hn : n≠0)

local notation "d" => C.unweightedExteriorDerivative hs
local notation "eD" => C.twistedExteriorDerivative hs
local notation "B" => C.correctedHilbertRemainder n hA
local notation "F" => C.deRhamHilbertPhase hs

local notation "hgraph" => C.correctedHilbertGraph_mem hs n hG hA hn

local notation "DL" => C.deRhamHodgeLeft n hA hs hG hn
local notation "DR" => C.deRhamHodgeRight n hA hs hG hn

theorem deRhamHodgeDualAction (g : Q) : star ((DL).ambientAction g)*(DR).ambientAction g=1 :=
  Dirac.dualAction_compat U C.hilbertLinearRep_unitary S g

local notation "H" => C.deRhamHodgeCycleData n hA hs hG hn
local notation "hD" => C.deRhamHodgeDualAction n hA hs hG hn

theorem deRhamHodgeCycle_one_toKK (len : ContinuousLength Q)
    (hproper : ∀ r : ℝ, IsCompact {g : Q | len g≤r}) :
    ((H).fiber len hproper hD 1).toKK=(iota len (C.deRhamOrdinaryPhaseCycle hs)).toKK := by
  exact Dirac.graphAmbientEndpoint_toKK DL DR C.deRhamHilbertAct C.deRhamHilbertAct_one C.deRhamHilbertAct_mul Γ F
    C.deRhamHilbertParity_selfAdjoint (C.deRhamHilbertPhase_selfAdjoint hs) C.deRhamHilbertParityOperator_sq
    (C.deRhamHilbertPhase_odd hs) C.deRhamHilbertParity_translate
    (C.deRhamHilbertPhase_square_defect_compact hs) (C.deRhamHilbertPhase_translate_compact hs)
    (C.deRhamHilbertPhase_translate_continuous hs) C.deRhamHilbertAct_continuous C.deRhamHilbert_countablyGenerated
    len A hsmall n (C.hilbertCorrectionStep_commute n hA) (C.hilbertCorrectionStep_translate_compact n hA)
    (C.hilbertCorrectionStep_translate_continuous n hA) S (C.correctedHilbertAmbient_similarity n hA)
    (C.correctedHilbertAmbient_inv_similarity n hA) rfl rfl
    (Dirac.dualDiracPhase_eq (C.twistedExteriorDerivative_closed hs) (C.twistedExteriorDerivative_dense hs)
      (C.twistedDirac_selfAdjoint hs)) rfl hproper hD (H).grading_pair (H).left_grade_action (H).right_grade_action
    (H).left_phase_odd (H).right_phase_odd (H).commute_weight (H).phase_pair (H).left_phase_sq (H).right_phase_sq

theorem deRhamHodgeCycle_zero_toKK (len : ContinuousLength Q)
    (hproper : ∀ r : ℝ, IsCompact {g : Q | len g≤r}) :
    ((H).fiber len hproper hD 0).toKK=(iota len (C.deRhamOrdinaryPhaseCycle hs)).toKK :=
  (BanachCycle.toKK_eq_of_homotopy ((H).homotopy len hproper hD)).trans
    (C.deRhamHodgeCycle_one_toKK n hA hs hG hn len hproper)

end Bost.Lafforgue.Chart

module

public import Bost.Almost.GraphHilbertStep
public import Bost.Almost.GraphHilbertAmbient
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

local instance graphHodgeExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance graphHodgeStar : (IsometricAction.trivial : IsometricAction ℂ Q ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance graphHodgeInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance graphHodgeComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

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

abbrev deRhamHodgeRight :=
  Dirac.correctedRightHodgeData S B hgraph U (C.unweightedGraph_group_mem hs) C.hilbertLinearRep_norm
    (C.correctedRemainder_commutator_compact n hA) (C.correctedRemainder_commutator_continuous n hA)
    (C.twistedExteriorDerivative_closed hs) (C.twistedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_square hs)
    (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_gap hs) C.hilbertLinearRep_unitary C.hilbertLinearRep_strong
    (C.correctedAmbient_commutator_compact n hA) (C.correctedAmbient_commutator_continuous n hA)
    (C.deRhamHilbertPhase_group_commutator_compact hs) (C.deRhamHilbertPhase_group_commutator_continuous hs)

abbrev deRhamHodgeLeft :=
  Dirac.correctedLeftHodgeData S B hgraph (C.unweightedExteriorDerivative_dense hs) U (C.unweightedGraph_group_mem hs)
    C.hilbertLinearRep_norm (C.correctedRemainder_commutator_compact n hA) (C.correctedRemainder_commutator_continuous n hA)
    (C.twistedExteriorDerivative_closed hs) (C.twistedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_square hs)
    (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_gap hs) C.hilbertLinearRep_unitary C.hilbertLinearRep_strong
    (C.correctedAmbient_commutator_compact n hA) (C.correctedAmbient_commutator_continuous n hA)
    (C.deRhamHilbertPhase_group_commutator_compact hs) (C.deRhamHilbertPhase_group_commutator_continuous hs)

local notation "DL" => C.deRhamHodgeLeft n hA hs hG hn
local notation "DR" => C.deRhamHodgeRight n hA hs hG hn

abbrev deRhamHodgeCycleData : Dirac.GraphHodgeCycleData DL DR Γ :=
  Dirac.correctedHodgePairCycleData S B hgraph (C.unweightedExteriorDerivative_dense hs)
    U (C.unweightedGraph_group_mem hs) C.hilbertLinearRep_norm
    (C.correctedRemainder_commutator_compact n hA) (C.correctedRemainder_commutator_continuous n hA)
    (C.twistedExteriorDerivative_closed hs) (C.twistedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_square hs)
    (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_gap hs) C.hilbertLinearRep_unitary C.hilbertLinearRep_strong
    (C.correctedAmbient_commutator_compact n hA) (C.correctedAmbient_commutator_continuous n hA)
    (C.deRhamHilbertPhase_group_commutator_compact hs) (C.deRhamHilbertPhase_group_commutator_continuous hs)
    Γ C.deRhamHilbertParity_selfAdjoint C.deRhamHilbertParityOperator_sq
    (C.twistedExteriorDerivative_anticommute_grading hs) C.hilbertLinearRep_commute_grading
    (C.correctedHilbertAmbient_even n hA) (C.deRhamHilbertPhase_square_defect_compact hs)

end Bost.Lafforgue.Chart

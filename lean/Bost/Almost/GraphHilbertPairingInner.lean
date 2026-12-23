module

public import Bost.Almost.GraphHilbertPairingGeneric
public import Bost.Almost.GraphHilbertChartDefs
public import Bost.Almost.GraphHilbertCharts
public import Bost.Almost.GraphHilbertChartDifferential
public import Bost.Almost.GraphHilbertSimilarity
public import Bost.Almost.GraphCycleTransport
public import Bost.Almost.HilbertLeftGraph
public import Bost.Almost.DeRhamFieldGrade

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance graphPairInnerExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
attribute [local instance] graphHodgeInner graphHodgeComplete

variable (hA : ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp‖<1)
  (hs : C.region s 2) (hG : ‖((s/n:ℝ):ℂ) • C.rhoWedgeGraph (t:=0) (p:=2)*C.localKGraph (s:=0) hp‖<1)
  (hn : n≠0)

local notation "S" => C.correctedHilbertAmbient n hA
local notation "B" => C.correctedHilbertRemainder n hA
local notation "U" => C.hilbertLinearRep
local notation "hgraph" => C.correctedHilbertGraph_mem hs n hG hA hn
local notation "hc" => C.twistedExteriorDerivative_closed hs
local notation "hd" => C.twistedExteriorDerivative_dense hs
local notation "hsq" => C.twistedExteriorDerivative_square hs
local notation "hT" => C.twistedDirac_selfAdjoint hs
local notation "hgap" => C.twistedDirac_gap hs
local notation "DR" => C.deRhamHodgeRight n hA hs hG hn
local notation "DL" => C.deRhamHodgeLeft n hA hs hG hn
local notation "HL" => Dirac.correctedGraphLeftEquiv S B hgraph (C.unweightedExteriorDerivative_dense hs) hc hd hsq hT hgap
local notation "HR" => Dirac.correctedGraphRightEquiv S B hgraph hc hd hsq hT hgap
local notation "D" => C.Edom 0 2
local notation "D'" => C.EdomDual (s:=0) (p:=2) (q:=2)
local notation "E" => C.rightGraphToUnweighted hs
local notation "E'" => C.leftGraphToUnweightedAdjoint hs
local notation "e" => C.zeroWeightedEquiv
local notation "Γ" => C.deRhamParityOperator
local notation "G" => C.weightedFormGrading 0 2
local notation "PR" => (Dirac.NormalizedGraphData.K DR+Dirac.NormalizedGraphData.W DR*(1-Dirac.NormalizedGraphData.K DR))
local notation "PL" => (Dirac.NormalizedGraphData.K DL+Dirac.NormalizedGraphData.W DL*(1-Dirac.NormalizedGraphData.K DL))
local notation "c" => (Dirac.hilbertPairWeightBound PL PR)⁻¹

local notation "r" => C.deRhamNormalizedRight n hA hs hG hn
local notation "l" => C.deRhamNormalizedLeft n hA hs hG hn
local notation "T" => C.deRhamCorrectedT (t:=0) (p:=2) hp s n hA
local notation "Dcorr" => C.deRhamCorrectedD (t:=0) (p:=2) hp s n hG

theorem deRhamNormalizedPairing_inner (x : Conj L2) (y : L2) :
    Dirac.normalizedPairing DL DR 0 x y=c • ⟪(HL (Conj.ofConj x)).val.1,(HR y).val.1⟫_ℂ := by
  exact Dirac.correctedGraph_normalizedPairing S B hgraph (C.unweightedExteriorDerivative_dense hs) hc hd hsq hT hgap
    U (C.unweightedGraph_group_mem hs) C.hilbertLinearRep_norm
    (C.correctedRemainder_commutator_compact n hA) (C.correctedRemainder_commutator_continuous n hA)
    C.hilbertLinearRep_unitary C.hilbertLinearRep_strong
    (C.correctedAmbient_commutator_compact n hA) (C.correctedAmbient_commutator_continuous n hA)
    (C.deRhamHilbertPhase_group_commutator_compact hs) (C.deRhamHilbertPhase_group_commutator_continuous hs) x y

end Bost.Lafforgue.Chart

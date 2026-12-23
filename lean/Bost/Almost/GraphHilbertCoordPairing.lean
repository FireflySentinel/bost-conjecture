module

public import Bost.Almost.GraphHilbertChartDefs
public import Bost.Almost.GraphHilbertCharts
public import Bost.Almost.GraphHilbertChartDifferential
public import Bost.Almost.GraphHilbertPairing
public import Bost.Almost.GraphHilbertGroup
public import Bost.Almost.GraphHilbertGradeNormalized
public import Bost.Almost.GraphHilbertSimilarity
public import Bost.Almost.GraphHilbertTargets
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

local instance graphCoordPairingExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
attribute [local instance] graphHodgeInner graphHodgeComplete

variable (hA : C.SmallAmbient s n)
  (hs : C.region s 2) (hG : C.SmallGraph s n)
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

section CycleEndpoint

local notation "H" => C.deRhamHodgeCycleData n hA hs hG hn
local notation "hD" => C.deRhamHodgeDualAction n hA hs hG hn
local notation "α" => (IsometricAction.trivial : IsometricAction ℂ Q ℂ)

variable {len : ContinuousLength Q}
    (hproper : ∀ R : ℝ, IsCompact {g : Q | len g≤R})
    (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (l' : (C.EdomDual (s:=0) (p:=2) (q:=2)) ≃L[ℂ] y.E.Left) (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right)

local notation "x" => Dirac.GraphHodgeCycleData.fiber len hproper hD H 0
local notation "ly" => ContinuousLinearEquiv.trans l l'
local notation "ry" => ContinuousLinearEquiv.trans r r'

variable (hLP : ∀ a z, y.E.left a z=a • z) (hRP : ∀ a z, y.E.right a z=a • z)
    (hLS : ∀ a z, y.cov.left a z=a • z) (hRS : ∀ a z, y.cov.right.representation a z=a • z)
    (hP : ∀ v w, y.E.pairing (l' v) (r' w)=C.formBilinear (s:=0) (p:=2) (q:=2) v.val.1 w.val.1)
    (hRG : ∀ g z, r' ((C.deRhamRightActionAt (s:=0) (p:=2) (by norm_num) hp).action g z)=
      y.cov.group.rightAction.action g (r' z))
    (hRΓ : ∀ z, r' (C.deRhamRightGrade (s:=0) (p:=2) z)=y.grading.2 (r' z))

include hP in
theorem deRhamNormalizedPairing_target (v : Conj L2) (w : L2) :
    y.E.pairing (ly v) (ry w)=Dirac.normalizedPairing DL DR 0 v w :=
  C.transportPairing_target y l' r' l r (fun v w => Dirac.normalizedPairing DL DR 0 v w)
    (C.deRhamNormalizedPairing n hA hs hG hn) hP v w

end CycleEndpoint

end Bost.Lafforgue.Chart

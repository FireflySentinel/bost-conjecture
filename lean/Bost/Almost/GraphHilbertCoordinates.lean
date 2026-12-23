module

public import Bost.Almost.GraphHilbertChartDefs
public import Bost.Almost.GraphHilbertCharts
public import Bost.Almost.GraphHilbertChartDifferential
public import Bost.Almost.GraphHilbertPairing
public import Bost.Almost.GraphHilbertGroup
public import Bost.Almost.GraphHilbertGradeNormalized
public import Bost.Almost.GraphHilbertSimilarity
public import Bost.Almost.GraphHilbertTargets
public import Bost.Almost.GraphHilbertCoordPairing
public import Bost.Almost.GraphHilbertCoordGroup
public import Bost.Almost.GraphHilbertCoordGrade
public import Bost.Almost.GraphHilbertCoordinatesTransport
public import Bost.Almost.GraphCycleTransport
public import Bost.Almost.HilbertLeftGraph
public import Bost.Almost.DeRhamFieldGrade

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

local instance graphCoordFinalExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance graphCoordFinalStar {Q : Type} [Group Q] [TopologicalSpace Q] :
    (IsometricAction.trivial : IsometricAction ℂ Q ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local instance graphCoordFinalUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)
attribute [local instance] graphHodgeInner graphHodgeComplete

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ) (hA : C.SmallAmbient s n)
    (hs : C.region s 2) (hG : C.SmallGraph s n) (hn : n≠0)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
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

theorem deRhamNormalizedRight_differential_smallGraph (x : L2) :
    r ((DR).differential x)=Dcorr (r x) := by
  apply C.Edom_first_injective_all (t:=0) (p:=2) (by norm_num) hp
  apply (e).injective
  have h₁ : (Dcorr (r x)).val.1=(r x).val.2+T (r x).val.1 :=
    C.deRhamCorrectedD_first (t:=0) (p:=2) (by norm_num) hp s n hG hA hn (r x)
  have h₂ := C.deRhamNormalizedRight_second n hA hs hG hn x
  have hB : e (T (r x).val.1)=B (e (r x).val.1) := by
    change e (T (r x).val.1)=e (T ((e).symm (e (r x).val.1)))
    exact congrArg (fun v => e (T v)) ((e).symm_apply_apply _).symm
  refine (C.deRhamNormalizedRight_first n hA hs hG hn ((DR).differential x)).trans ?_
  refine Eq.trans ?_ ((congrArg e h₁).trans ((e).map_add _ _)).symm
  refine (congrArg (S).symm (Dirac.hodgeGraphWeight_on_differential hc hd hsq hT x)).trans ?_
  refine (sub_add_cancel ((S).symm ((DR).differential x)) (B ((S).symm (PR x)))).symm.trans ?_
  exact congrArg₂ (·+·) h₂.symm
    ((congrArg B (C.deRhamNormalizedRight_first n hA hs hG hn x)).symm.trans hB.symm)

end

theorem deRhamNormalizedDifferential_target
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ) (hA : C.SmallAmbient s n)
    (hs : C.region s 2) (hG : C.SmallGraph s n) (hn : n≠0) {len : ContinuousLength Q}
    (y : BanachCycle.{0} (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right) (Dy : y.E.Operator)
    (hRDiff : ∀ z, r' (C.deRhamCorrectedD (t:=0) (p:=2) (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞) s n hG z)=Dy.2 (r' z))
    (w : Lp (Lam V) 2 C.vol) :
    r' (C.deRhamNormalizedRight n hA hs hG hn ((C.deRhamHodgeRight n hA hs hG hn).differential w))=
      Dy.2 (r' (C.deRhamNormalizedRight n hA hs hG hn w)) :=
  (congrArg r' (C.deRhamNormalizedRight_differential_smallGraph n hA hs hG hn w)).trans
    (hRDiff (C.deRhamNormalizedRight n hA hs hG hn w))

open Bost.Analytic.BanachPair in
theorem deRhamOrdinaryPhase_toKK_of_graphContraction
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ) (hA : C.SmallAmbient s n)
    (hs : C.region s 2) (hG : C.SmallGraph s n) (hn : n≠0) {len : ContinuousLength Q}
    (hproper : ∀ R : ℝ, IsCompact {g : Q | len g≤R})
    (y : BanachCycle.{0} (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (l' : (C.EdomDual (s:=0) (p:=2) (q:=2)) ≃L[ℂ] y.E.Left) (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right)
    (hLP : ∀ a z, y.E.left a z=a • z) (hRP : ∀ a z, y.E.right a z=a • z)
    (hLS : ∀ a z, y.cov.left a z=a • z) (hRS : ∀ a z, y.cov.right.representation a z=a • z)
    (hP : ∀ v w, y.E.pairing (l' v) (r' w)=C.formBilinear (s:=0) (p:=2) (q:=2) v.val.1 w.val.1)
    (hRG : ∀ g z, r' ((C.deRhamRightActionAt (s:=0) (p:=2) (by norm_num) (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)).action g z)=
      y.cov.group.rightAction.action g (r' z))
    (hRΓ : ∀ z, r' (C.deRhamRightGrade (s:=0) (p:=2) z)=y.grading.2 (r' z))
    (hy : ∀ a : ℂ, y.cov.sourceOperator a=a • operatorId y.E)
    (Dy Jy : y.E.Operator) (hDy : y.E.IsModuleOperator Dy) (hJy : y.InE Dy Jy)
    (hY : y.op=Dy+composeOperator Jy (composeOperator Dy Jy))
    (hRDiff : ∀ z, r' (C.deRhamCorrectedD (t:=0) (p:=2) (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞) s n hG z)=Dy.2 (r' z)) :
    y.toKK=(iota len (C.deRhamOrdinaryPhaseCycle hs)).toKK :=
  Dirac.normalizedGraph_toKK_of_coordinates
    (C.deRhamHodgeCycle_zero_toKK n hA hs hG hn len hproper) y
    (C.deRhamNormalizedLeft n hA hs hG hn) (C.deRhamNormalizedRight n hA hs hG hn) l' r' hLP hRP hLS hRS
    (C.deRhamNormalizedPairing_target n hA hs hG hn y l' r' hP)
    (C.deRhamNormalizedGroup_target n hA hs hG hn y r' hRG)
    (C.deRhamNormalizedGrade_target n hA hs hG hn y r' hRΓ)
    hy Dy Jy hDy hJy hY
    (C.deRhamNormalizedDifferential_target n hA hs hG hn y r' Dy hRDiff)

end Bost.Lafforgue.Chart

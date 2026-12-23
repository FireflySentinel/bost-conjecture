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

local instance graphCoordGroupExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
attribute [local instance] graphHodgeInner graphHodgeComplete

theorem deRhamNormalizedGroup_target (hA : C.SmallAmbient s n)
    (hs : C.region s 2) (hG : C.SmallGraph s n) (hn : n≠0) {len : ContinuousLength Q}
    (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right)
    (hRG : ∀ g z, r' ((C.deRhamRightActionAt (s:=0) (p:=2) (by norm_num) (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)).action g z)=
      y.cov.group.rightAction.action g (r' z))
    (g : Q) (w : Lp (Lam V) 2 C.vol) :
    ContinuousLinearEquiv.trans (C.deRhamNormalizedRight n hA hs hG hn) r'
        ((C.deRhamHodgeRight n hA hs hG hn).interpolatedOp 0 g w)=
      y.cov.group.rightAction.action g
        (ContinuousLinearEquiv.trans (C.deRhamNormalizedRight n hA hs hG hn) r' w) :=
  (ContinuousLinearEquiv.trans_apply _ _ _).trans
    (((congrArg r' (C.deRhamNormalizedRight_group n hA hs hG hn g w)).trans
      (hRG g (C.deRhamNormalizedRight n hA hs hG hn w))).trans
        (congrArg (y.cov.group.rightAction.action g) (ContinuousLinearEquiv.trans_apply _ _ _).symm))

end Bost.Lafforgue.Chart

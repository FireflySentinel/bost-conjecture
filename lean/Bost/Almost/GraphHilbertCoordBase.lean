module

public import Bost.Almost.GraphHilbertTargets
public import Bost.Almost.GraphHilbertCoordPairing
public import Bost.Almost.GraphHilbertCoordGroup
public import Bost.Almost.GraphHilbertCoordGrade
public import Bost.Almost.GraphCycleTransport

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance graphCoordBaseExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] graphHodgeInner graphHodgeComplete

def deRhamNormalizedBaseIso (hA : C.SmallAmbient s n)
    (hs : C.region s 2) (hG : C.SmallGraph s n) (hn : n≠0) {len : ContinuousLength Q}
    (hproper : ∀ R : ℝ, IsCompact {g : Q | len g≤R})
    (y : BanachCycle.{0} (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (l' : (C.EdomDual (s:=0) (p:=2) (q:=2)) ≃L[ℂ] y.E.Left) (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right)
    (hLP : ∀ a z, y.E.left a z=a • z) (hRP : ∀ a z, y.E.right a z=a • z)
    (hLS : ∀ a z, y.cov.left a z=a • z) (hRS : ∀ a z, y.cov.right.representation a z=a • z)
    (hP : ∀ v w, y.E.pairing (l' v) (r' w)=C.formBilinear (s:=0) (p:=2) (q:=2) v.val.1 w.val.1)
    (hRG : ∀ g z, r' ((C.deRhamRightActionAt (s:=0) (p:=2) (by norm_num) (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)).action g z)=
      y.cov.group.rightAction.action g (r' z))
    (hRΓ : ∀ z, r' (C.deRhamRightGrade (s:=0) (p:=2) z)=y.grading.2 (r' z)) :
    ScalarCycleBaseIso (Dirac.GraphHodgeCycleData.fiber len hproper (C.deRhamHodgeDualAction n hA hs hG hn)
      (C.deRhamHodgeCycleData n hA hs hG hn) 0) y :=
  Dirac.normalizedGraphBaseIso_of_right (C.deRhamHodgeLeft n hA hs hG hn) (C.deRhamHodgeRight n hA hs hG hn) hproper
    (C.deRhamHodgeDualAction n hA hs hG hn) C.deRhamParityOperator (C.deRhamHodgeCycleData n hA hs hG hn) 0 y
    ((C.deRhamNormalizedLeft n hA hs hG hn).trans l') ((C.deRhamNormalizedRight n hA hs hG hn).trans r')
    hLP hRP hLS hRS
    (C.deRhamNormalizedPairing_target n hA hs hG hn y l' r' hP)
    (C.deRhamNormalizedGroup_target n hA hs hG hn y r' hRG)
    (C.deRhamNormalizedGrade_target n hA hs hG hn y r' hRΓ)

end Bost.Lafforgue.Chart

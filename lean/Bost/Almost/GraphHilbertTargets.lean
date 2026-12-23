module

public import Bost.Almost.GraphHilbertChartDefs

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q)

local instance graphTargetsExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local notation "D" => C.Edom 0 2
local notation "D'" => C.EdomDual (s:=0) (p:=2) (q:=2)
attribute [local instance] graphHodgeInner graphHodgeComplete

abbrev SmallAmbient (C : Chart V Q) (s : ℝ) (n : ℕ) : Prop :=
  ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) (p:=2) hp‖<1

abbrev SmallGraph (C : Chart V Q) (s : ℝ) (n : ℕ) : Prop :=
  ‖((s/n:ℝ):ℂ) • C.rhoWedgeGraph (t:=0) (p:=2)*C.localKGraph (s:=0) (p:=2) hp‖<1

variable {len : ContinuousLength Q}
    (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (l' : (C.EdomDual (s:=0) (p:=2) (q:=2)) ≃L[ℂ] y.E.Left) (r' : (C.Edom 0 2) ≃L[ℂ] y.E.Right)

omit [IsTopologicalGroup Q] in
theorem transportPairing_target (l : Conj L2 ≃L[ℂ] (C.EdomDual (s:=0) (p:=2) (q:=2)))
    (r : L2 ≃L[ℂ] (C.Edom 0 2)) (N : Conj L2 → L2 → ℂ)
    (h : ∀ v w, C.formBilinear (s:=0) (p:=2) (q:=2) (l v).val.1 (r w).val.1=N v w)
    (hP : ∀ v w, y.E.pairing (l' v) (r' w)=C.formBilinear (s:=0) (p:=2) (q:=2) v.val.1 w.val.1)
    (v : Conj L2) (w : L2) :
    y.E.pairing (ContinuousLinearEquiv.trans l l' v) (ContinuousLinearEquiv.trans r r' w)=N v w :=
  (hP (l v) (r w)).trans (h v w)

omit [IsTopologicalGroup Q] in
theorem transportGrade_target (r : L2 ≃L[ℂ] (C.Edom 0 2))
    (S : L2 → L2)
    (h : ∀ w, r (S w)=C.deRhamRightGrade (s:=0) (p:=2) (r w))
    (hRΓ : ∀ z, r' (C.deRhamRightGrade (s:=0) (p:=2) z)=y.grading.2 (r' z))
    (w : L2) :
    ContinuousLinearEquiv.trans r r' (S w)=y.grading.2 (ContinuousLinearEquiv.trans r r' w) :=
  (congrArg r' (h w)).trans (hRΓ (r w))

omit [IsTopologicalGroup Q] in
theorem transportOperator_target (r : L2 ≃L[ℂ] (C.Edom 0 2))
    (S : L2 → L2) (S' : D → D) (R : y.E.Right → y.E.Right)
    (h : ∀ w, r (S w)=S' (r w)) (hR : ∀ z, r' (S' z)=R (r' z)) (w : L2) :
    ContinuousLinearEquiv.trans r r' (S w)=R (ContinuousLinearEquiv.trans r r' w) :=
  (congrArg r' (h w)).trans (hR (r w))

end Bost.Lafforgue.Chart

module

public import Bost.Almost.UnaugmentedPair
public import Bost.Almost.GraphCovariance

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.region s p) (hq : q ≠ ∞)

local notation "B" => C.formBilinear (s := s) (p := p) (q := q)

theorem formBilinear_act (g : Q) (y : C.wLp (-s) q) (x : C.wLp s p) : B (C.chartAct (-s) q g y) x = B y (C.chartAct s p g⁻¹ x) := by
  have he := C.hatAct_pair (s := s) (p := p) (q := q) g (0,y) (0,x)
  change C.hatPair (0,C.chartAct (-s) q g y) (0,x) = C.hatPair (0,y) (0,C.chartAct s p g⁻¹ x) at he
  rw [← C.scalarAugmentedPairing_eq,← C.scalarAugmentedPairing_eq] at he
  simpa only [scalarAugmentPairing_apply,zero_mul,zero_add] using he

include hz in
theorem deRhamRight_mem (g : Q) (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (C.chartAct s p g x.1,C.chartAct s p g x.2) ∈ C.Edom s p := C.actOp_mem_Edom hz.2.2.1.le g x hx

theorem pairingDualGraph_invariant {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (P : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (A : Y →L[ℂ] Y) (T : X →L[ℂ] X)
    (hA : ∀ y x, P (A y) x = P y (T x)) (hD : ∀ x ∈ D, (T x.1,T x.2) ∈ D)
    (y : Y × Y) (hy : y ∈ pairingDualGraph P D) : (A y.1,A y.2) ∈ pairingDualGraph P D := by
  intro x hx
  change P (A y.2) x.1 = P (A y.1) x.2
  rw [hA,hA]
  exact hy _ (hD x hx)

include hz in
theorem deRhamLeft_mem (g : Q) (y : C.wLp (-s) q × C.wLp (-s) q) (hy : y ∈ C.EdomDual (s := s) (p := p) (q := q)) :
    (C.chartAct (-s) q g y.1,C.chartAct (-s) q g y.2) ∈ C.EdomDual (s := s) (p := p) (q := q) :=
  pairingDualGraph_invariant B (C.Edom s p) (C.chartAct (-s) q g) (C.chartAct s p g⁻¹)
    (C.formBilinear_act g) (C.deRhamRight_mem hz g⁻¹) y hy

def deRhamRightAction : WeightedAction (𝕜 := ℂ) (C.graphLength (s := s)) (C.Edom s p) :=
  diagInvariantAction (C.formWeightedAction s p hz.2.1) (C.Edom s p) (C.deRhamRight_mem hz)

def deRhamLeftAction : WeightedAction (𝕜 := ℂ) (C.graphLength (s := s)) (C.EdomDual (s := s) (p := p) (q := q)) :=
  (diagInvariantAction (C.formWeightedAction (-s) q hq) (C.EdomDual (s := s) (p := p) (q := q)) (C.deRhamLeft_mem hz)).enlargeLength
    (fun g => by change |-s| * C.orbitLength g ≤ |s| * C.orbitLength g; rw [abs_neg])

def deRhamCovariance : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
    (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (C.graphLength (s := s)) (C.deRhamPair (s := s) (p := p) (q := q)) := by
  apply scalarCovariance _ (fun _ _ => rfl) (fun _ _ => rfl) (C.deRhamLeftAction hz hq) (C.deRhamRightAction hz)
  intro g y x
  change B (C.chartAct (-s) q g y.val.1) (C.chartAct s p g x.val.1) = B y.val.1 x.val.1
  rw [C.formBilinear_act]
  exact congrArg (B y.val.1) ((C.chartActEquiv s p g).symm_apply_apply x.val.1)

end Bost.Lafforgue.Chart

module

public import Bost.Almost.GraphCycle
public import Bost.Almost.GraphGroup
public import Bost.Almost.ScalarCovariance

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p)

omit [MeasurableSpace V] [BorelSpace V] [Fact (1 ≤ p)] in
theorem region_of_regionA_zero (hz : C.regionA s 0 p) : C.region s p := by
  simpa only [add_zero] using hz.2.2

local notation "hr" => C.region_of_regionA_zero hz

abbrev graphLength := C.orbitLength.scale |s| (abs_nonneg s)

theorem hatFormAct_inverse {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    C.hatFormAct s p g⁻¹ (C.hatFormAct s p g x) = x := by
  apply Prod.ext
  · rfl
  · exact (C.chartActEquiv s p g).symm_apply_apply x.2

def augmentedCovariance (hq : q ≠ ∞) :
    WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
      (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (C.graphLength (s := s)) (C.augmentedPair (q := q) hz) := by
  apply scalarCovariance (C.augmentedPair (q := q) hz) (fun _ _ => rfl) (fun _ _ => rfl)
    (C.leftGraphWeightedAction hr hq) (C.rightGraphWeightedAction hr)
  intro g y x
  change (1/2 : ℂ) * C.hatPair (C.hatFormAct (-s) q g y.val.1) (C.hatFormAct s p g x.val.1) =
    (1/2 : ℂ) * C.hatPair y.val.1 x.val.1
  have h := C.hatAct_pair (s := s) (p := p) (q := q) g y.val.1 (C.hatFormAct s p g x.val.1)
  change C.hatPair (C.hatFormAct (-s) q g y.val.1) (C.hatFormAct s p g x.val.1) =
    C.hatPair y.val.1 (C.hatFormAct s p g⁻¹ (C.hatFormAct s p g x.val.1)) at h
  rw [h,C.hatFormAct_inverse]

end Bost.Lafforgue.Chart

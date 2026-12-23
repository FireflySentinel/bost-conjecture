module

public import Bost.Almost.DeRhamDualCore

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option Elab.async false


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem deRhamCorePair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : C.testDualCore) (x : testFormSubmodule (V := V)) :
    graphPairingCLM (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p) (C.EdomDual (s := s) (p := p) (q := q))
      (C.testDualGraphEmb y) (C.testFormGraphEmb x) = C.testFormPairing y.val.1 x := by
  rw [graphPairingCLM_apply]
  change C.formBilinear (s := s) (p := p) (q := q) (C.testFormAmbientEmb (-s) q y.val.1) (C.testFormAmbientEmb s p x) = C.testFormPairing y.val.1 x
  exact (C.testFormPairing_independent (s := s) (p := p) (q := q) y.val.1 x).trans (C.testFormPairing_apply y.val.1 x).symm

end Bost.Lafforgue.Chart

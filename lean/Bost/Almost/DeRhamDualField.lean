module

public import Bost.Almost.DeRhamLeftField
public import Bost.Almost.DeRhamCorePairing

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option Elab.async false


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

universe u

variable {Z : Type u} [TopologicalSpace Z]
  (ρ σ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hσ : Continuous σ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] [∀ z, Fact (1 ≤ ENNReal.ofReal (σ z).2.val)]
  [∀ z, (ENNReal.ofReal (ρ z).2.val).HolderConjugate (ENNReal.ofReal (σ z).2.val)]
  (hσρ : ∀ z, (σ z).1 = -(ρ z).1)

abbrev deRhamFieldPair : FieldPair.{u,0,0} Z where
  L := C.deRhamLeftField ρ σ hσ hσρ
  R := C.deRhamRightField ρ hρ
  pair z := graphPairingCLM
    (C.formBilinear (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val))
    (C.Edom (ρ z).1 (ENNReal.ofReal (ρ z).2.val))
    (C.EdomDual (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val))
  pair_le z x y := graphPairingCLM_bound
    (C.formBilinear (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val))
    (C.Edom (ρ z).1 (ENNReal.ofReal (ρ z).2.val))
    (C.EdomDual (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val))
    (C.formBilinear_norm (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)) x y
  corePair y x := C.testFormPairing y.val.1 x
  pair_emb z y x := C.deRhamCorePair (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)
    (q := ENNReal.ofReal (σ z).2.val) y x

end Bost.Lafforgue.Chart

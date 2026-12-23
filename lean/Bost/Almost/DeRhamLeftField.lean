module

public import Bost.Almost.DeRhamDualCore
public import Bost.Almost.SubmoduleField

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option Elab.async false


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

variable {Z : Type*} [TopologicalSpace Z]
  (ρ σ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hσ : Continuous σ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] [∀ z, Fact (1 ≤ ENNReal.ofReal (σ z).2.val)]
  [∀ z, (ENNReal.ofReal (ρ z).2.val).HolderConjugate (ENNReal.ofReal (σ z).2.val)]
  (hσρ : ∀ z, (σ z).1 = -(ρ z).1)

include hσ hσρ in
theorem deRhamLeftField_norm (ω : C.testDualCore) : Continuous fun z => ‖C.testDualGraphEmb (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val) ω‖ := by
  have h := (C.continuous_paired_test_norm ω.val.1.val ω.val.2.val ω.val.1.property ω.val.2.property).comp hσ
  refine h.congr fun z => ?_
  change max _ _ = max ‖C.testFormAmbientEmb (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) ω.val.1‖
    ‖C.testFormAmbientEmb (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) ω.val.2‖
  rw [C.testFormAmbientEmb_apply,C.testFormAmbientEmb_apply,C.testFormWeighted_norm,C.testFormWeighted_norm]
  rw [← hσρ z]
  rfl

abbrev deRhamLeftField : BanachField Z := by
  let X (z : Z) : Type := C.wLp (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) × C.wLp (-(ρ z).1) (ENNReal.ofReal (σ z).2.val)
  let D (z : Z) : Submodule ℂ (X z) := C.EdomDual (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)
  let N := testFormSubmodule (V := V) × testFormSubmodule (V := V)
  let M : Type := ↥C.testDualCore
  letI : AddCommGroup M := @Submodule.addCommGroup ℂ N _ _ _ (C.testDualCore)
  letI : Module ℂ M := @Submodule.module ℂ N _ _ _ (C.testDualCore)
  let emb (z : Z) : M →ₗ[ℂ] D z := C.testDualGraphEmb (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)
  refine BanachField.ofSubmodules D (M := M) (fun z => (isClosed_pairingDualGraph (C.formBilinear (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)) (C.Edom (ρ z).1 (ENNReal.ofReal (ρ z).2.val)))) emb ?_
  intro ω
  exact C.deRhamLeftField_norm ρ σ hσ hσρ ω

end Bost.Lafforgue.Chart

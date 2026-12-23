module

public import Bost.Almost.DeRhamField
public import Bost.Almost.UnaugmentedPair

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def testFormAmbientEmb (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    testFormSubmodule (V := V) →ₗ[ℂ] C.wLp s p :=
  (LinearMap.fst ℂ (C.wLp s p) (C.wLp s p)).comp ((C.Edom s p).subtype.comp (C.testFormGraphEmb (s := s) (p := p)))

@[simp] theorem testFormAmbientEmb_apply (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : testFormSubmodule (V := V)) :
    C.testFormAmbientEmb s p ω = C.testFormWeighted ω := rfl

def testFormDerivative : testFormSubmodule (V := V) →ₗ[ℂ] testFormSubmodule (V := V) where
  toFun ω := ⟨ω.val.d,GraphCutoff.isTest_d ω.property⟩
  map_add' ω η := Subtype.ext (TForm.d_add (fun k => (ω.property k).1) (fun k => (η.property k).1))
  map_smul' c ω := Subtype.ext (TForm.d_csmul (fun k => (ω.property k).1) c)

theorem testFormPairing_independent {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (η ω : testFormSubmodule (V := V)) :
    C.formBilinear (s := s) (p := p) (q := q) (C.testFormAmbientEmb (-s) q η) (C.testFormAmbientEmb s p ω) =
      ∫ x, Lam.bil V (C.frmT η.val x) (C.frmT ω.val x) ∂C.vol := by
  rw [C.formBilinear_apply,C.testFormAmbientEmb_apply,C.testFormAmbientEmb_apply]
  apply integral_congr_ae
  filter_upwards [C.pt_coe_ambOf (C.pt_isTest_continuous η.val η.property).aestronglyMeasurable,
    C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable] with x hx hy
  exact congrArg₂ (Lam.bil V) hx hy

def testFormPairing : testFormSubmodule (V := V) →ₗ[ℂ] testFormSubmodule (V := V) →ₗ[ℂ] ℂ := by
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : (2:ℝ≥0∞).HolderConjugate 2 := inferInstance
  let B := C.formBilinear (s := 0) (p := 2) (q := 2)
  exact
  { toFun := fun y => (B (C.testFormAmbientEmb (-0) 2 y)).toLinearMap.comp (C.testFormAmbientEmb 0 2)
    map_add' y z := LinearMap.ext fun x => by simp only [LinearMap.comp_apply,coe_coe,map_add,add_apply,LinearMap.add_apply]
    map_smul' a y := LinearMap.ext fun x => by simp only [LinearMap.comp_apply,coe_coe,map_smul,smul_apply,LinearMap.smul_apply,RingHom.id_apply] }

theorem testFormPairing_apply (η ω : testFormSubmodule (V := V)) :
    C.testFormPairing η ω = ∫ x, Lam.bil V (C.frmT η.val x) (C.frmT ω.val x) ∂C.vol := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let : (2:ℝ≥0∞).HolderConjugate 2 := inferInstance
  exact C.testFormPairing_independent (s := 0) (p := 2) (q := 2) η ω

abbrev testDualCore : Submodule ℂ (testFormSubmodule (V := V) × testFormSubmodule (V := V)) where
  carrier := {y | ∀ x : testFormSubmodule (V := V), C.testFormPairing y.2 x = C.testFormPairing y.1 (testFormDerivative x)}
  zero_mem' := by intro x; simp
  add_mem' {y z} hy hz := by
    intro x
    change C.testFormPairing (y.2+z.2) x = C.testFormPairing (y.1+z.1) (testFormDerivative x)
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hy x,hz x]
  smul_mem' c y hy := by
    intro x
    change C.testFormPairing (c • y.2) x = C.testFormPairing (c • y.1) (testFormDerivative x)
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,hy x]

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem testDualCore_mem (y : C.testDualCore) :
    (C.testFormAmbientEmb (-s) q y.val.1,C.testFormAmbientEmb (-s) q y.val.2) ∈ C.EdomDual (s := s) (p := p) (q := q) := by
  let B := C.formBilinear (s := s) (p := p) (q := q)
  let L : (C.wLp s p × C.wLp s p) →L[ℂ] ℂ :=
    (B (C.testFormAmbientEmb (-s) q y.val.2)).comp (ContinuousLinearMap.fst ℂ _ _)-
      (B (C.testFormAmbientEmb (-s) q y.val.1)).comp (ContinuousLinearMap.snd ℂ _ _)
  have h (x : C.Edom s p) : L x.val = 0 := by
    have hd := C.testFormGraphEmb_dense (s := s) (p := p)
    let U := L.comp (C.Edom s p).subtypeL
    change x ∈ LinearMap.ker U.toLinearMap
    apply (closure_minimal (s := Set.range (C.testFormGraphEmb (s := s) (p := p))) ?_ U.isClosed_ker) (hd x)
    rintro _ ⟨ω,rfl⟩
    change B (C.testFormAmbientEmb (-s) q y.val.2) (C.testFormAmbientEmb s p ω) -
      B (C.testFormAmbientEmb (-s) q y.val.1) (C.testFormAmbientEmb s p (testFormDerivative ω)) = 0
    rw [C.testFormPairing_independent,C.testFormPairing_independent,← C.testFormPairing_apply,← C.testFormPairing_apply]
    exact sub_eq_zero.mpr (y.property ω)
  intro x hx
  exact sub_eq_zero.mp (h ⟨x,hx⟩)

def testDualGraphEmb : C.testDualCore →ₗ[ℂ] C.EdomDual (s := s) (p := p) (q := q) where
  toFun y := ⟨(C.testFormAmbientEmb (-s) q y.val.1,C.testFormAmbientEmb (-s) q y.val.2),C.testDualCore_mem y⟩
  map_add' _y _z := Subtype.ext (Prod.ext (map_add (C.testFormAmbientEmb (-s) q) _ _) (map_add (C.testFormAmbientEmb (-s) q) _ _))
  map_smul' _a _y := Subtype.ext (Prod.ext (map_smul (C.testFormAmbientEmb (-s) q) _ _) (map_smul (C.testFormAmbientEmb (-s) q) _ _))

end Bost.Lafforgue.Chart

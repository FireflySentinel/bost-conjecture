module

public import Bost.Almost.DeRhamDualCore
public import Bost.Almost.DualCommonRegularizer
public import Bost.Almost.FormTransposeTest

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)

local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "D" => C.EdomDual (s := s) (p := p) (q := q)

theorem pairingDualGraph_regularize {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (B₀ : Y →L[ℂ] X →L[ℂ] ℂ) (D₀ : Submodule ℂ (X × X))
    (P W : X →L[ℂ] X) (P' W' : Y →L[ℂ] Y)
    (hP : ∀ y x, B₀ (P' y) x = B₀ y (P x)) (hW : ∀ y x, B₀ (W' y) x = B₀ y (W x))
    (h : ∀ x ∈ D₀, (P x.1,P x.2+W x.1) ∈ D₀) (y : pairingDualGraph B₀ D₀) :
    (P' y.val.1,P' y.val.2-W' y.val.1) ∈ pairingDualGraph B₀ D₀ := by
  intro x hx
  change B₀ (P' y.val.2-W' y.val.1) x.1 = B₀ (P' y.val.1) x.2
  rw [B₀.map_sub,sub_apply,hP,hW,hP]
  have h' := y.property _ (h x hx)
  change B₀ y.val.2 (P x.1) = B₀ y.val.1 (P x.2+W x.1) at h'
  rw [map_add] at h'
  rw [h',add_sub_cancel_right]

abbrev dualRegularized (P W : C.wLp s p →L[ℂ] C.wLp s p) (y : D) : C.wLp (-s) q × C.wLp (-s) q :=
    (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt P y.val.1,C.formTranspose (s := s) (p := p) (q := q) hp1 hpt P y.val.2-C.formTranspose (s := s) (p := p) (q := q) hp1 hpt W y.val.1)

theorem dualGraph_regularize (P W : C.wLp s p →L[ℂ] C.wLp s p)
    (h : ∀ x ∈ C.Edom s p, (P x.1,P x.2+W x.1) ∈ C.Edom s p) (y : D) :
    C.dualRegularized hp1 hpt P W y ∈ D :=
  pairingDualGraph_regularize B (C.Edom s p) P W (C.formTranspose hp1 hpt P) (C.formTranspose hp1 hpt W)
    (C.formTranspose_pair hp1 hpt P) (C.formTranspose_pair hp1 hpt W) h y

theorem dualGraph_test_of_components (y : D)
    (h₁ : ∃ ω : TForm V, ω.IsTest ∧ (y.val.1 : C.Amb) = C.ambOf (C.frmT ω))
    (h₂ : ∃ ω : TForm V, ω.IsTest ∧ (y.val.2 : C.Amb) = C.ambOf (C.frmT ω)) :
    ∃ u : C.testDualCore, C.testDualGraphEmb (s := s) (p := p) (q := q) u = y := by
  obtain ⟨ω,hω,he⟩ := h₁
  obtain ⟨η,hη,hf⟩ := h₂
  let a : testFormSubmodule (V := V) := ⟨ω,hω⟩
  let b : testFormSubmodule (V := V) := ⟨η,hη⟩
  have ha : C.testFormAmbientEmb (-s) q a = y.val.1 := Subtype.ext he.symm
  have hb : C.testFormAmbientEmb (-s) q b = y.val.2 := Subtype.ext hf.symm
  have hc : (a,b) ∈ C.testDualCore := by
    intro x
    have h := y.property _ (C.testFormGraphEmb (s := s) (p := p) x).property
    change B y.val.2 (C.testFormAmbientEmb s p x) = B y.val.1 (C.testFormAmbientEmb s p (testFormDerivative x)) at h
    have e1 : B (C.testFormAmbientEmb (-s) q b) (C.testFormAmbientEmb s p x) = C.testFormPairing b x :=
      (C.testFormPairing_independent (s := s) (p := p) (q := q) b x).trans (C.testFormPairing_apply b x).symm
    have e2 : B (C.testFormAmbientEmb (-s) q a) (C.testFormAmbientEmb s p (testFormDerivative x)) = C.testFormPairing a (testFormDerivative x) :=
      (C.testFormPairing_independent (s := s) (p := p) (q := q) a (testFormDerivative x)).trans (C.testFormPairing_apply a (testFormDerivative x)).symm
    exact e1.symm.trans ((congrArg (fun z : C.wLp (-s) q => B z (C.testFormAmbientEmb s p x)) hb).trans
      (h.trans ((congrArg (fun z : C.wLp (-s) q => B z (C.testFormAmbientEmb s p (testFormDerivative x))) ha).symm.trans e2)))
  exact ⟨⟨(a,b),hc⟩,Subtype.ext (Prod.ext ha hb)⟩


def dualGraphRegularized (P W : C.wLp s p →L[ℂ] C.wLp s p)
    (h : ∀ x ∈ C.Edom s p, (P x.1,P x.2+W x.1) ∈ C.Edom s p) (y : D) : D :=
  ⟨C.dualRegularized hp1 hpt P W y,C.dualGraph_regularize hp1 hpt P W h y⟩

theorem testForm_sub_of_test (f g : C.wLp (-s) q)
    (hf : ∃ ω : TForm V, ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω))
    (hg : ∃ ω : TForm V, ω.IsTest ∧ (g : C.Amb) = C.ambOf (C.frmT ω)) :
    ∃ ω : TForm V, ω.IsTest ∧ (f-g : C.Amb) = C.ambOf (C.frmT ω) := by
  obtain ⟨ω,hω,hω'⟩ := hf
  obtain ⟨η,hη,hη'⟩ := hg
  let a : testFormSubmodule (V := V) := ⟨ω,hω⟩
  let b : testFormSubmodule (V := V) := ⟨η,hη⟩
  let w := a-b
  refine ⟨w.val,w.property,?_⟩
  have h := map_sub (C.testFormAmbientEmb (-s) q) a b
  change C.testFormAmbientEmb (-s) q w = C.testFormAmbientEmb (-s) q a-C.testFormAmbientEmb (-s) q b at h
  have h1 : C.testFormAmbientEmb (-s) q a = f := Subtype.ext hω'.symm
  have h2 : C.testFormAmbientEmb (-s) q b = g := Subtype.ext hη'.symm
  have h3 := h.trans (congrArg₂ (· - ·) h1 h2)
  exact (congrArg Subtype.val h3).symm

theorem dualGraphRegularized_test (P W : C.wLp s p →L[ℂ] C.wLp s p)
    (h : ∀ x ∈ C.Edom s p, (P x.1,P x.2+W x.1) ∈ C.Edom s p) (y : D)
    (hP : ∀ f : C.wLp (-s) q, ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose hp1 hpt P f : C.Amb) = C.ambOf (C.frmT ω))
    (hW : ∀ f : C.wLp (-s) q, ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose hp1 hpt W f : C.Amb) = C.ambOf (C.frmT ω)) :
    ∃ u : C.testDualCore, C.testDualGraphEmb (s := s) (p := p) (q := q) u = C.dualGraphRegularized hp1 hpt P W h y :=
  C.dualGraph_test_of_components (C.dualGraphRegularized hp1 hpt P W h y) (hP y.val.1)
    (C.testForm_sub_of_test _ _ (hP y.val.2) (hW y.val.1))

end Bost.Lafforgue.Chart

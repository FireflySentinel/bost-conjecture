module
public import Bost.Almost.DeRhamTransposeCompatibility
public import Bost.Almost.DeRhamLocalChain
public import Bost.Almost.DeRhamLeftWedge
public import Bost.Almost.DeRhamRawField
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s t : ℝ} {p q r v : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ v)]
    [p.HolderConjugate q] [r.HolderConjugate v]

set_option backward.isDefEq.respectTransparency false in
theorem transpose_test_pairHat (hp₁ : 1 < p) (hp : p ≠ ∞) (T : C.wLp s p →L[ℂ] C.wLp s p)
    (y : testFormSubmodule (V := V)) (x : ℂ × (V → Lam V)) (hx : C.IsTestF x.2) :
    C.pairHat (0,(C.formTranspose (s := s) (q := q) hp₁ hp T (C.testFormAmbientEmb (-s) q y) : C.Amb)) (C.ambOf' x) =
      C.pairHat (0,C.ambOf (C.frmT y.val)) (0,(T (C.hatTest s p x hx).2 : C.Amb)) := by
  let a := C.testFormAmbientEmb (-s) q y
  let b := (C.hatTest s p x hx).2
  let u := C.formTranspose (s := s) (q := q) hp₁ hp T a
  have h := C.formTranspose_pair hp₁ hp T a b
  have h₁ := C.formBilinear_apply u b
  have h₂ := C.formBilinear_apply a (T b)
  change C.pairHat (0,(u:C.Amb)) (C.ambOf' x)=_
  have h₃ : (b : C.Amb) = C.ambOf x.2 := rfl
  have h₄ : (a : C.Amb) = C.ambOf (C.frmT y.val) := rfl
  unfold pairHat ambOf' pairing
  simp only [zero_mul,zero_add]
  exact (congrArg (fun z : C.Amb => ∫ w, Lam.bil V (u.val w) (z w) ∂C.vol) h₃.symm).trans
    (h₁.symm.trans (h.trans (h₂.trans (congrArg (fun z : C.Amb => ∫ w, Lam.bil V (z w) ((T b).val w) ∂C.vol) h₄))))

set_option backward.isDefEq.respectTransparency false in
theorem formTranspose_test_independent (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) (hq : q ≠ ∞) (hv : v ≠ ∞)
    (T : C.wLp s p →L[ℂ] C.wLp s p) (U : C.wLp t r →L[ℂ] C.wLp t r)
    (hTU : ∀ (x : ℂ × (V → Lam V)) (hx : C.IsTestF x.2), (T (C.hatTest s p x hx).2 : C.Amb) = (U (C.hatTest t r x hx).2 : C.Amb))
    (y : testFormSubmodule (V := V)) :
    (C.formTranspose (q := q) hp₁ hp T (C.testFormAmbientEmb (-s) q y) : C.Amb) =
      (C.formTranspose (q := v) hr₁ hr U (C.testFormAmbientEmb (-t) v y) : C.Amb) := by
  let a := C.formTranspose (q := q) hp₁ hp T (C.testFormAmbientEmb (-s) q y)
  let b := C.formTranspose (q := v) hr₁ hr U (C.testFormAmbientEmb (-t) v y)
  have ha : LocallyIntegrable (a.val : V → Lam V) C.vol := C.locallyIntegrable_of_memLp_wt Fact.out hq a.property
  have hb : LocallyIntegrable (b.val : V → Lam V) C.vol := C.locallyIntegrable_of_memLp_wt Fact.out hv b.property
  apply congrArg Prod.snd (C.pairHat_eq_of_test (y := (0,a.val)) (z := (0,b.val)) ha hb ?_)
  intro x hx
  exact (C.transpose_test_pairHat hp₁ hp T y x hx).trans
    ((congrArg (fun f : C.Amb => C.pairHat (0,C.ambOf (C.frmT y.val)) (0,f)) (hTU x hx)).trans
      (C.transpose_test_pairHat hr₁ hr U y x hx).symm)

theorem formTranspose_test_independent_core (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) (hq : q ≠ ∞) (hv : v ≠ ∞)
    (T : C.wLp s p →L[ℂ] C.wLp s p) (U : C.wLp t r →L[ℂ] C.wLp t r)
    (hTU : ∀ ω : testFormSubmodule (V := V), (T (C.testFormWeighted ω) : C.Amb) = (U (C.testFormWeighted ω) : C.Amb))
    (y : testFormSubmodule (V := V)) :
    (C.formTranspose (q := q) hp₁ hp T (C.testFormAmbientEmb (-s) q y) : C.Amb) =
      (C.formTranspose (q := v) hr₁ hr U (C.testFormAmbientEmb (-t) v y) : C.Amb) := by
  apply C.formTranspose_test_independent hp₁ hp hr₁ hr hq hv T U _ y
  intro x hx
  obtain ⟨ω,hω,he⟩ := hx
  let z : testFormSubmodule (V := V) := ⟨ω,hω⟩
  have h₁ : (C.hatTest s p x ⟨ω,hω,he⟩).2 = C.testFormWeighted z :=
    Subtype.ext (congrArg C.ambOf he)
  have h₂ : (C.hatTest t r x ⟨ω,hω,he⟩).2 = C.testFormWeighted z :=
    Subtype.ext (congrArg C.ambOf he)
  exact (congrArg (fun f : C.wLp s p => (T f : C.Amb)) h₁).trans
    ((hTU z).trans (congrArg (fun f : C.wLp t r => (U f : C.Amb)) h₂).symm)

theorem localKTranspose_test_independent (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (hq : q ≠ ∞) (hv : v ≠ ∞) (y : testFormSubmodule (V := V)) :
    (C.formTranspose (q := q) hp₁ hp (C.KOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) =
      (C.formTranspose (q := v) hr₁ hr (C.KOp (s := t) hr) (C.testFormAmbientEmb (-t) v y) : C.Amb) :=
  C.formTranspose_test_independent_core hp₁ hp hr₁ hr hq hv (C.KOp hp) (C.KOp hr)
    (fun x => (congrArg Subtype.val (C.KOp_testForm hp x)).trans (congrArg Subtype.val (C.KOp_testForm hr x)).symm) y

theorem localETranspose_test_independent (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (hq : q ≠ ∞) (hv : v ≠ ∞) (y : testFormSubmodule (V := V)) :
    (C.formTranspose (q := q) hp₁ hp (C.EOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) =
      (C.formTranspose (q := v) hr₁ hr (C.EOp (s := t) hr) (C.testFormAmbientEmb (-t) v y) : C.Amb) :=
  C.formTranspose_test_independent_core hp₁ hp hr₁ hr hq hv (C.EOp hp) (C.EOp hr)
    (fun x => (congrArg Subtype.val (C.EOp_testForm hp x)).trans (congrArg Subtype.val (C.EOp_testForm hr x)).symm) y

end Bost.Lafforgue.Chart

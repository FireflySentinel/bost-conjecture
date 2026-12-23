module

public import Bost.Almost.ThetaForm
public import Bost.Almost.DeRhamField

@[expose] public section

noncomputable section
open ContinuousLinearMap MeasureTheory Set Topology
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev thetaTestForm (a : ℝ) (ω : TForm V) : TForm V := TForm.smulFun (rhoExp a) ω

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaTestForm_isTest (a : ℝ) (ω : TForm V) (hω : ω.IsTest) : (thetaTestForm a ω).IsTest := by
  intro k
  refine ⟨(contDiff_rhoExp a).of_le (by simp) |>.smul (hω k).1,?_⟩
  exact (hω k).2.smul_left (f := rhoExp a)

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaTestForm_raw (a : ℝ) (ω : TForm V) : C.frmT (thetaTestForm a ω) = thetaRaw (-a) (C.frmT ω) := by
  funext x
  rw [C.frmT_smulFun]
  simp only [thetaRaw,rhoExp,neg_mul,neg_neg]

def thetaDerivGraphMap (a : ℝ) (h : s=t+a) : (C.wLp t p × C.wLp t p) →L[ℂ] (C.wLp s p × C.wLp s p) :=
  (C.thetaFormOp (-a) (by linarith : s=t- -a)).prodMap (C.thetaFormOp (-a) (by linarith : s=t- -a)) |>.comp
    ((ContinuousLinearMap.fst ℂ _ _).prod (ContinuousLinearMap.snd ℂ _ _ + ((a:ℂ) • C.rhoWedgeOp t p).comp (ContinuousLinearMap.fst ℂ _ _)))

theorem thetaGraphMap_test (a : ℝ) (h : s=t+a) (ω : testFormSubmodule (V := V)) :
    C.thetaDerivGraphMap a h (C.testFormGraphEmb (s := t) (p := p) ω).val =
      (C.testFormGraphEmb (s := s) (p := p) ⟨thetaTestForm a ω.val,thetaTestForm_isTest a ω.val ω.property⟩).val := by
  let f := C.testFormWeighted (s := t) (p := p) ω
  let g := C.testFormWeightedD (s := t) (p := p) ω
  apply Prod.ext
  · apply Subtype.ext
    change (C.thetaFormOp (-a) (by linarith : s=t- -a) f : C.Amb) = C.ambOf (C.frmT (thetaTestForm a ω.val))
    rw [C.thetaFormOp_raw _ _ _ (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable rfl,C.thetaTestForm_raw]
  · apply Subtype.ext
    let u := C.rhoWedgeOp t p f
    have hu : (u : C.Amb) = C.ambOf (C.frmT (rhoWedgeForm ω.val)) := C.rhoWedgeOp_test ω.val ω.property f rfl
    have huC : Continuous (C.frmT (rhoWedgeForm ω.val)) := by
      rw [← show C.wedgeRaw (fderiv ℝ rhoP) (C.frmT ω.val) = C.frmT (rhoWedgeForm ω.val) by rw [wedgeRaw,C.unfrm_frmT]]
      exact C.wedgeRaw_continuous ((Chart.contDiff_rhoP (V := V)).continuous_fderiv (by simp)) (C.pt_isTest_continuous ω.val ω.property)
    have hgC := C.pt_isTest_continuous ω.val.d (GraphCutoff.isTest_d ω.property)
    have he : (g+(a:ℂ) • u : C.Amb) = C.ambOf (C.frmT (ω.val.d+a • rhoWedgeForm ω.val)) := by
      rw [hu,← C.pt_ambOf_smul (a:ℂ) huC.aestronglyMeasurable]
      have hco : (g : C.Amb) = C.ambOf (C.frmT ω.val.d) := rfl
      rw [hco,← C.pt_ambOf_add hgC.aestronglyMeasurable (huC.aestronglyMeasurable.const_smul (a:ℂ))]
      apply congrArg C.ambOf
      change C.frmT ω.val.d+(a:ℂ) • C.frmT (rhoWedgeForm ω.val) = C.frmT (ω.val.d+(a:ℂ) • rhoWedgeForm ω.val)
      rw [C.pt_frmT_add,C.pt_frmT_smul]
    have hC : AEStronglyMeasurable (C.frmT (ω.val.d+a • rhoWedgeForm ω.val)) C.vol := by
      change AEStronglyMeasurable (C.frmT (ω.val.d+(a:ℂ) • rhoWedgeForm ω.val)) C.vol
      rw [C.pt_frmT_add,C.pt_frmT_smul]
      exact hgC.aestronglyMeasurable.add (huC.aestronglyMeasurable.const_smul (a:ℂ))
    change (C.thetaFormOp (-a) (by linarith : s=t- -a) (g+(a:ℂ) • u) : C.Amb) = C.ambOf (C.frmT ((thetaTestForm a ω.val).d))
    rw [C.thetaFormOp_raw _ _ _ hC he,rhoExpForm_derivative a ω.val (fun k => (ω.property k).1),C.thetaTestForm_raw]

private theorem map_mem_of_dense_graph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {D : Submodule ℂ E} {W : Submodule ℂ F}
    (hW : IsClosed (W : Set F)) (T : E →L[ℂ] F) {K : Type}
    (e : K → D) (he : DenseRange e) (h : ∀ z, T (e z).val ∈ W) (u : D) : T u.val ∈ W := by
  have hZ : IsClosed {x : D | T x.val ∈ W} := hW.preimage (T.continuous.comp continuous_subtype_val)
  have hR : Set.range e ⊆ {x : D | T x.val ∈ W} := Set.range_subset_iff.mpr h
  exact closure_minimal hR hZ (he u)

theorem thetaGraphMap_mem (a : ℝ) (h : s=t+a) (x : C.wLp t p × C.wLp t p) (hx : x ∈ C.Edom t p) :
    C.thetaDerivGraphMap a h x ∈ C.Edom s p := by
  let T : (C.wLp t p × C.wLp t p) →L[ℂ] (C.wLp s p × C.wLp s p) := C.thetaDerivGraphMap a h
  have hD : IsClosed (C.Edom s p : Set (C.wLp s p × C.wLp s p)) := (C.testGraph s p).isClosed_topologicalClosure
  apply map_mem_of_dense_graph hD T (C.testFormGraphEmb (s := t) (p := p)) (C.testFormGraphEmb_dense (s := t) (p := p)) _ ⟨x,hx⟩
  intro ω
  have he := C.thetaGraphMap_test (t := t) (s := s) (p := p) a h ω
  exact he.symm ▸ (C.testFormGraphEmb (s := s) (p := p) ⟨thetaTestForm a ω.val,thetaTestForm_isTest a ω.val ω.property⟩).property

theorem rhoWedgeOp_coe {s : ℝ} (f : C.wLp s p) : ((C.rhoWedgeOp s p f : C.Amb) : V → Lam V) =ᵐ[C.vol]
    fun x => C.wedgeField (fderiv ℝ rhoP) x (f.val x) := by
  unfold rhoWedgeOp
  exact (C.wedgeMulOp_coe _ _ _ _ f).trans (.of_forall fun x => (C.wedgeField_apply (fderiv ℝ rhoP) x f.val).symm)

theorem thetaFormOp_commute_rhoWedgeOp (a : ℝ) (h : s=t-a) (f : C.wLp t p) :
    C.thetaFormOp a h (C.rhoWedgeOp t p f) = C.rhoWedgeOp s p (C.thetaFormOp a h f) := by
  apply Subtype.ext
  apply AEEqFun.ext
  have h₁ := C.th_coe_thetaAmb a (C.rhoWedgeOp t p f : C.Amb)
  have h₂ := C.th_coe_thetaAmb a (f : C.Amb)
  have h₃ := C.rhoWedgeOp_coe f
  have h₄ := C.rhoWedgeOp_coe (C.thetaFormOp a h f)
  change ((C.thetaFormOp a h (C.rhoWedgeOp t p f) : C.Amb) : V → Lam V) =ᵐ[C.vol] _
  rw [C.thetaFormOp_amb]
  filter_upwards [h₁,h₂,h₃,h₄] with x ha hb hc hd
  rw [ha,hd]
  change ((Real.exp (-(a * rhoP x)):ℝ):ℂ) • (C.rhoWedgeOp t p f : C.Amb) x =
    C.wedgeField (fderiv ℝ rhoP) x ((C.thetaFormOp a h f : C.Amb) x)
  rw [hc,C.thetaFormOp_amb,hb]
  exact (map_smul _ _ _).symm

@[simp] theorem thetaDerivGraphMap_apply (a : ℝ) (h : s=t+a) (x : C.wLp t p × C.wLp t p) :
    C.thetaDerivGraphMap a h x = (C.thetaFormOp (-a) (by linarith : s=t- -a) x.1,
      C.thetaFormOp (-a) (by linarith : s=t- -a) (x.2+((a:ℂ) • C.rhoWedgeOp t p) x.1)) := rfl

private theorem thetaCancel {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) (B : Y →L[ℂ] X)
    (a : ℝ) (u v : X) (w : Y) (hw : w = A v) (hu : B (A u) = u) :
    B (A (u + (a:ℂ) • v) + ((-a:ℝ):ℂ) • w) = u := by
  rw [hw, ← map_smul, ← map_add, Complex.ofReal_neg, neg_smul, add_neg_cancel_right]
  exact hu

theorem thetaDerivGraphMap_inverse (a : ℝ) (h : s=t+a) (x : C.wLp t p × C.wLp t p) :
    C.thetaDerivGraphMap (-a) (by linarith : t=s+ -a) (C.thetaDerivGraphMap a h x) = x := by
  rw [C.thetaDerivGraphMap_apply,C.thetaDerivGraphMap_apply]
  apply Prod.ext
  · exact C.thetaFormOp_inverse (-a) (by linarith) x.1
  · let A := C.thetaFormOp (p := p) (-a) (by linarith : s=t- -a)
    let B := C.thetaFormOp (p := p) a (by linarith : t=s-a)
    let J := C.rhoWedgeOp t p
    simp only [smul_apply,neg_neg]
    change B (A (x.2+(a:ℂ) • J x.1)+((-a:ℝ):ℂ) • C.rhoWedgeOp s p (A x.1)) = x.2
    have he : C.rhoWedgeOp s p (A x.1) = A (J x.1) := (C.thetaFormOp_commute_rhoWedgeOp (-a) (by linarith) x.1).symm
    have hi : B (A x.2) = x.2 := by
      apply Subtype.ext
      change (C.thetaFormOp (t := s) (s := t) (p := p) a _ (A x.2) : C.Amb) = x.2.val
      rw [C.thetaFormOp_amb]
      have hA : (A x.2 : C.Amb) = C.thetaAmb (-a) x.2 := rfl
      rw [hA]
      simpa only [neg_neg] using C.thetaAmb_neg (-a) x.2
    exact thetaCancel (X := C.wLp t p) (Y := C.wLp s p) A B a x.2 (J x.1)
      (C.rhoWedgeOp s p (A x.1)) he hi

def thetaDerivGraphRestrict (a : ℝ) (h : s=t+a) : C.Edom t p →L[ℂ] C.Edom s p :=
  ((C.thetaDerivGraphMap a h).comp (C.Edom t p).subtypeL).codRestrict _ (fun x => C.thetaGraphMap_mem a h x.val x.property)

def thetaDerivGraphEquiv (a : ℝ) (h : s=t+a) : C.Edom t p ≃L[ℂ] C.Edom s p := by
  let f := C.thetaDerivGraphRestrict (p := p) a h
  let g := C.thetaDerivGraphRestrict (p := p) (-a) (by linarith : t=s+ -a)
  have h₁ : Function.LeftInverse g f := fun x => Subtype.ext (C.thetaDerivGraphMap_inverse a h x.val)
  have h₂ : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    let h' : t=s+ -a := by linarith
    change C.thetaDerivGraphMap (p := p) a h (C.thetaDerivGraphMap (p := p) (-a) h' x.val) = x.val
    have he (b : ℝ) (hb : s=t+b) (e : b = a) :
        C.thetaDerivGraphMap (p := p) b hb (C.thetaDerivGraphMap (p := p) (-a) h' x.val) =
          C.thetaDerivGraphMap (p := p) a h (C.thetaDerivGraphMap (p := p) (-a) h' x.val) := by
      subst b
      rfl
    exact (he (-(-a)) (by linarith) (neg_neg a)).symm.trans
      (C.thetaDerivGraphMap_inverse (p := p) (-a) h' x.val)
  exact ContinuousLinearEquiv.equivOfInverse f g h₁ h₂

end Bost.Lafforgue.Chart

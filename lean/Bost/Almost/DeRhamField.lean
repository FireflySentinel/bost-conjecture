module

public import Bost.Almost.FieldNorm
public import Bost.Almost.FieldSections
public import Bost.Lafforgue.Poincare.EquivariantConvDerivOp

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Set Topology

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

set_option backward.isDefEq.respectTransparency false

def testFormSubmodule : Submodule ℂ (TForm V) where
  carrier := {ω | ω.IsTest}
  zero_mem' := fun k => ⟨contDiff_const,by change HasCompactSupport (fun _ : V => 0); exact HasCompactSupport.zero⟩
  add_mem' hω hη := fun k => ⟨(hω k).1.add (hη k).1,(hω k).2.add (hη k).2⟩
  smul_mem' c ω hω k := by
    refine ⟨(hω k).1.const_smul c,?_⟩
    change HasCompactSupport (fun x => c • ω k x)
    exact HasCompactSupport.smul_left (f := fun _ : V => c) (hω k).2

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def testFormWeighted (ω : testFormSubmodule (V := V)) : C.wLp s p := ⟨C.ambOf (C.frmT ω.val),C.pt_test_mem ω.val ω.property s p⟩

def testFormWeightedD (ω : testFormSubmodule (V := V)) : C.wLp s p :=
  ⟨C.ambOf (C.frmT ω.val.d),C.pt_test_mem ω.val.d (GraphCutoff.isTest_d ω.property) s p⟩

def testFormGraphEmb : testFormSubmodule (V := V) →ₗ[ℂ] C.Edom s p where
  toFun ω := ⟨(C.testFormWeighted ω,C.testFormWeightedD ω),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω.val,ω.property,rfl,rfl⟩)⟩
  map_add' ω η := by
    have hω' : (ω.val).Smooth := fun k => (ω.property k).1
    have hη' : (η.val).Smooth := fun k => (η.property k).1
    have hc := C.pt_ambOf_add (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable
      (C.pt_isTest_continuous η.val η.property).aestronglyMeasurable
    have hd := C.pt_ambOf_add (C.pt_isTest_continuous ω.val.d (GraphCutoff.isTest_d ω.property)).aestronglyMeasurable
      (C.pt_isTest_continuous η.val.d (GraphCutoff.isTest_d η.property)).aestronglyMeasurable
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change C.ambOf (C.frmT (ω.val+η.val)) = C.ambOf (C.frmT ω.val)+C.ambOf (C.frmT η.val)
      rw [C.pt_frmT_add,hc]
    · change C.ambOf (C.frmT (ω.val+η.val).d) = C.ambOf (C.frmT ω.val.d)+C.ambOf (C.frmT η.val.d)
      rw [TForm.d_add hω' hη',C.pt_frmT_add,hd]
  map_smul' a ω := by
    have hω' : (ω.val).Smooth := fun k => (ω.property k).1
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change C.ambOf (C.frmT (a • ω.val)) = a • C.ambOf (C.frmT ω.val)
      rw [C.pt_frmT_smul,C.pt_ambOf_smul a (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable]
    · change C.ambOf (C.frmT (a • ω.val).d) = a • C.ambOf (C.frmT ω.val.d)
      rw [TForm.d_csmul hω' a,C.pt_frmT_smul,C.pt_ambOf_smul a (C.pt_isTest_continuous ω.val.d (GraphCutoff.isTest_d ω.property)).aestronglyMeasurable]

theorem testFormGraphEmb_dense : DenseRange (C.testFormGraphEmb (s := s) (p := p)) := by
  intro x
  let A : testFormSubmodule (V := V) →ₗ[ℂ] (C.wLp s p × C.wLp s p) :=
    (C.Edom s p).subtype.comp (C.testFormGraphEmb (s := s) (p := p))
  have h : C.testGraph s p ≤ LinearMap.range A := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨ω,hω,hy1,hy2⟩
    refine ⟨⟨ω,hω⟩,?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact hy1.symm
    · exact hy2.symm
  have hx : x.val ∈ closure (Set.range A) := closure_mono (show (C.testGraph s p : Set _) ⊆ Set.range A from h) x.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,⟨z,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨C.testFormGraphEmb z,⟨z,rfl⟩,hy⟩

theorem testFormWeighted_norm (ω : testFormSubmodule (V := V)) : ‖C.testFormWeighted (s := s) (p := p) ω‖ =
    (eLpNorm (fun x => wt s x • C.frmT ω.val x) p C.vol).toReal := by
  rw [C.norm_wLp]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable] with x hx
  change wt s x • C.ambOf (C.frmT ω.val) x = _
  rw [hx]

theorem testFormWeightedD_norm (ω : testFormSubmodule (V := V)) : ‖C.testFormWeightedD (s := s) (p := p) ω‖ =
    (eLpNorm (fun x => wt s x • C.frmT ω.val.d x) p C.vol).toReal :=
  C.testFormWeighted_norm (s := s) (p := p) ⟨ω.val.d,GraphCutoff.isTest_d ω.property⟩

variable {Z : Type*} [TopologicalSpace Z] (ρ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

include hρ in
theorem deRhamRightField_norm (ω : testFormSubmodule (V := V)) :
    Continuous fun z => ‖C.testFormGraphEmb (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ω‖ := by
  have h := (C.continuous_paired_test_norm ω.val ω.val.d ω.property (GraphCutoff.isTest_d ω.property)).comp hρ
  refine h.congr fun z => ?_
  change max _ _ = max ‖C.testFormWeighted (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ω‖
    ‖C.testFormWeightedD (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ω‖
  rw [C.testFormWeighted_norm,C.testFormWeightedD_norm]
  rfl

def deRhamRightField : BanachField Z where
  Fiber z := C.Edom (ρ z).1 (ENNReal.ofReal (ρ z).2.val)
  complete z := (C.testGraph (ρ z).1 (ENNReal.ofReal (ρ z).2.val)).isClosed_topologicalClosure.completeSpace_coe
  Core := testFormSubmodule (V := V)
  emb z := C.testFormGraphEmb
  continuous_norm ω := by
    have h := (C.continuous_paired_test_norm ω.val ω.val.d ω.property (GraphCutoff.isTest_d ω.property)).comp hρ
    refine h.congr fun z => ?_
    change max _ _ = max ‖C.testFormWeighted (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ω‖
      ‖C.testFormWeightedD (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ω‖
    rw [C.testFormWeighted_norm,C.testFormWeightedD_norm]
    rfl

theorem deRhamRightField_dense (z : Z) : DenseRange ((C.deRhamRightField ρ hρ).emb z) := C.testFormGraphEmb_dense

end Bost.Lafforgue.Chart

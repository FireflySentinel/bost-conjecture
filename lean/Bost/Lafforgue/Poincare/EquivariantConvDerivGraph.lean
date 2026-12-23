module

public import Bost.Lafforgue.Poincare.EquivariantConvDerivOp

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem cutConvDerivOp_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (C.cutConvDerivOp hz hm hmb hm0 φ f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω.d))) := by
  have hco := C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  rw [← hf] at hco
  rw [C.cutConvDerivOp_amb]
  unfold cutConvDerivRaw
  rw [C.smoothConv_unfrm_congr φ hco,C.unfrm_frmT,smoothConv_d φ hω]
  congr 1
  funext x
  rw [C.frmT_smulFun]

theorem cutConvDeriv_graph_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P U : C.wLp s p →L[ℂ] C.wLp s p)
    (φ : ContDiffBump (0:V)) (m : V → ℝ)
    (hP : ∀ (ω : TForm V), ω.IsTest → ∀ f : C.wLp s p, (f : C.Amb) = C.ambOf (C.frmT ω) →
      (P f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω))))
    (hU : ∀ (ω : TForm V), ω.IsTest → ∀ f : C.wLp s p, (f : C.Amb) = C.ambOf (C.frmT ω) →
      (U f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω.d)))) :
    ∀ x ∈ C.Edom s p, P x.2 = U x.1 := by
  let F : C.wLp s p × C.wLp s p →L[ℂ] C.wLp s p :=
    P.comp (ContinuousLinearMap.snd ℂ _ _) - U.comp (ContinuousLinearMap.fst ℂ _ _)
  have hle : C.Edom s p ≤ LinearMap.ker F.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) F.isClosed_ker
    rintro x ⟨ω,hω,h1,h2⟩
    apply LinearMap.mem_ker.2
    change P x.2-U x.1 = 0
    apply sub_eq_zero.2
    exact Subtype.ext ((hP ω.d (GraphCutoff.isTest_d hω) x.2 h2).trans (hU ω hω x.1 h1).symm)
  intro x hx
  exact sub_eq_zero.mp (LinearMap.mem_ker.1 (hle hx))

theorem cutConvDeriv_graph_left {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (P U W : C.wLp s p →L[ℂ] C.wLp s p)
    (hU : ∀ x ∈ C.Edom s p, P x.2 = U x.1)
    (hPW : ∀ x ∈ C.Edom s p, (P x.1,P x.2+W x.1) ∈ C.Edom s p) :
    ∀ f, (P f,(U+W) f) ∈ C.Edom s p := by
  let F := P.prod (U+W)
  have hcl : IsClosed (F ⁻¹' (C.Edom s p : Set (C.wLp s p × C.wLp s p))) :=
    C.testGraph s p |>.isClosed_topologicalClosure.preimage F.continuous
  have hd := C.dense_test (s := s) hpt
  intro f
  apply (closure_minimal (s := {f : C.wLp s p | ∃ ω : TForm V, ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)}) ?_ hcl) (hd f)
  rintro f ⟨ω,hω,hf⟩
  have hmem : C.ambOf (C.frmT ω.d) ∈ C.wLp s p := C.pt_test_mem ω.d (GraphCutoff.isTest_d hω) s p
  let u : C.wLp s p := ⟨_,hmem⟩
  have hx : (f,u) ∈ C.Edom s p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_ofPred.2 ⟨ω,hω,hf,rfl⟩))
  have h := hPW (f,u) hx
  change (P f,(U+W) f) ∈ C.Edom s p
  rw [add_apply,← hU (f,u) hx]
  exact h

noncomputable def hatConvGraphDeriv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (_P U W : C.wLp s p →L[ℂ] C.wLp s p) : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inr ℂ ℂ _).comp
    ((U+W).comp (ContinuousLinearMap.snd ℂ _ _) + ((ContinuousLinearMap.id ℂ ℂ).smulRight (C.oneW hz)).comp (ContinuousLinearMap.fst ℂ _ _))

theorem hatConvGraphDeriv_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P U W : C.wLp s p →L[ℂ] C.wLp s p)
    (hL : ∀ f, (P f,(U+W) f) ∈ C.Edom s p) (x : ℂ × C.wLp s p) :
    (C.hatLiftScalar P x,C.hatConvGraphDeriv hz P U W x) ∈ C.Ehat s p := by
  apply (C.mem_Ehat_iff hz _).2
  refine ⟨rfl,?_⟩
  change (P x.2,(U+W) x.2+x.1 • C.oneW hz-x.1 • C.oneW hz) ∈ C.Edom s p
  rw [add_sub_cancel_right]
  exact hL x.2

theorem hatConvGraphDeriv_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P U W : C.wLp s p →L[ℂ] C.wLp s p)
    (hU : ∀ x ∈ C.Edom s p, P x.2 = U x.1) :
    ∀ x ∈ C.Ehat s p, C.hatLiftScalar P x.2 = (C.hatConvGraphDeriv hz P U W-C.hatConvGraphDefect hz P W) x.1 := by
  intro x hx
  have h := (C.mem_Ehat_iff hz x).1 hx
  apply Prod.ext
  · change x.2.1 = 0-0
    rw [sub_zero]
    exact h.1
  change P x.2.2 = (U x.1.2+W x.1.2+x.1.1 • C.oneW hz) -
    (W x.1.2+x.1.1 • (C.oneW hz-P (C.oneW hz)))
  have hh := hU _ h.2
  change P (x.2.2-x.1.1 • C.oneW hz) = U x.1.2 at hh
  rw [map_sub,map_smul] at hh
  rw [← hh,smul_sub]
  abel

end Chart

end Bost.Lafforgue

module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvOp
public import Bost.Lafforgue.Poincare.EquivariantGraphDefect

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem GraphCutoff.cut_eq_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R) {x : V} (hx : 2*R ≤ ‖x‖) :
    GraphCutoff.cut R x = 0 := by
  apply (GraphCutoff.bump (V := V)).zero_of_le_dist
  rw [dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hR.le]
  have h := (le_inv_mul_iff₀ hR).2 (by linarith : R*2 ≤ ‖x‖)
  exact h

theorem GraphCutoff.fderiv_cut_eq_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R) {x : V} (hx : 2*R < ‖x‖) :
    fderiv ℝ (GraphCutoff.cut R) x = 0 := by
  have h : GraphCutoff.cut R =ᶠ[𝓝 x] (0 : V → ℝ) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (Ioi_mem_nhds hx)] with y hy
    exact GraphCutoff.cut_eq_zero hR hy.le
  simp only [h.fderiv_eq,fderiv_zero,Pi.zero_apply]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem cutConvOp_ambOf {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) (f : C.wLp s p) {u : V → Lam V}
    (hu : Continuous u) (hf : (f : C.Amb) = C.ambOf u) :
    (C.cutConvOp hpt hA hm hmb hm0 φ hb f : C.Amb) = C.ambOf (C.cutConvRaw m φ u) := by
  have hco := C.pt_coe_ambOf hu.aestronglyMeasurable
  rw [← hf] at hco
  have he : C.cutConvRaw m φ (f : C.Amb) = C.cutConvRaw m φ u := by
    unfold cutConvRaw
    rw [C.chartConvRaw_congr φ hco]
  change (C.cutConvLin hpt hA hm hmb hm0 φ hb f : C.Amb) = _
  exact congrArg C.ambOf he

theorem cutConvRaw_frmT (m : V → ℝ) (φ : ContDiffBump (0:V)) (ω : TForm V) :
    C.cutConvRaw m φ (C.frmT ω) = C.frmT (TForm.smulFun m (smoothConv φ ω)) := by
  funext x
  simp only [cutConvRaw,chartConvRaw,C.unfrm_frmT,C.frmT_smulFun]

theorem cutConvRaw_isTest {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) {f : V → Lam V} (hf : LocallyIntegrable f C.vol) :
    C.IsTestF (C.cutConvRaw m φ f) := by
  refine ⟨TForm.smulFun m (smoothConv φ (C.unfrm f)),?_,?_⟩
  · intro k
    refine ⟨hm.smul (smoothConv_smooth φ (C.locallyIntegrable_unfrm hf) k),hmc.mono fun x hx => ?_⟩
    intro h
    apply hx
    change m x • smoothConv φ (C.unfrm f) k x = 0
    rw [h]
    exact zero_smul ℝ (smoothConv φ (C.unfrm f) k x)
  · funext x
    rw [C.frmT_smulFun]
    rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_smulFun_frmT (m : V → ℝ) (β : V → V →L[ℝ] ℝ) (ω : TForm V)
    (h : ∀ x, β x ≠ 0 → m x = 1) :
    C.wedgeRaw β (C.frmT (TForm.smulFun m ω)) = C.frmT (TForm.wedge β ω) := by
  funext x
  by_cases hx : β x = 0
  · have H (η : TForm V) : C.frmT (TForm.wedge β η) x = 0 := by
      have he (k : ℕ) : TForm.wedge β η k x = 0 := by
        cases k with
        | zero => rfl
        | succ k => exact (congrArg (fun z => wedge1 z (η k x)) hx).trans (wedge1_zero_left k _)
      rw [frmT,← WithLp.toLp_zero]
      congr 1
      funext k
      rw [frm,he,pt_zero_comp,map_zero]
      rfl
    rw [wedgeRaw,H,H]
  · calc _ = C.wedgeRaw β (C.frmT ω) x := C.wedgeRaw_point β (by
      rw [C.frmT_smulFun,h x hx,Complex.ofReal_one,one_smul])
      _ = _ := by rw [wedgeRaw,C.unfrm_frmT]

theorem scalarCutConv_operator_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P W : C.wLp s p →L[ℂ] C.wLp s p) (φ : ContDiffBump (0:V)) {m : V → ℝ}
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hP : ∀ (ω : TForm V), ω.IsTest → ∀ f : C.wLp s p, (f : C.Amb) = C.ambOf (C.frmT ω) →
      (P f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω))))
    (hW : ∀ (ω : TForm V), ω.IsTest → ∀ f : C.wLp s p, (f : C.Amb) = C.ambOf (C.frmT ω) →
      (W f : C.Amb) = C.ambOf (C.frmT (TForm.wedge (fderiv ℝ m) (smoothConv φ ω))))
    (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (P x.1,P x.2+W x.1) ∈ C.Edom s p := by
  let F : C.wLp s p × C.wLp s p →L[ℂ] C.wLp s p × C.wLp s p :=
    (P.comp (ContinuousLinearMap.fst ℂ _ _)).prod (P.comp (ContinuousLinearMap.snd ℂ _ _) + W.comp (ContinuousLinearMap.fst ℂ _ _))
  have he : C.Edom s p ≤ (C.Edom s p).comap F.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro y ⟨ω,hω,h1,h2⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_ofPred.2 ?_))
      let η := TForm.smulFun m (smoothConv φ ω)
      have hη : η.IsTest := by
        intro k
        have hk := smoothConv_isTest φ hω k
        refine ⟨hm.smul hk.1,hk.2.mono fun z hz => ?_⟩
        intro hz'
        exact hz (by change m z • smoothConv φ ω k z = 0; rw [hz']; exact smul_zero (A := Alt V k) (m z))
      refine ⟨η,hη,hP ω hω y.1 h1,?_⟩
      change ((P y.2+W y.1 : C.wLp s p) : C.Amb) = C.ambOf (C.frmT η.d)
      rw [Submodule.coe_add,hP ω.d (GraphCutoff.isTest_d hω) y.2 h2,hW ω hω y.1 h1]
      have hc : Continuous (C.frmT (TForm.smulFun m (smoothConv φ ω.d))) :=
        C.pt_continuous_frmT _ fun k => (hm.smul ((smoothConv_isTest φ (GraphCutoff.isTest_d hω) k).1)).continuous
      have hw : Continuous (C.frmT (TForm.wedge (fderiv ℝ m) (smoothConv φ ω))) := by
        have H := C.wedgeRaw_continuous (hm.continuous_fderiv (by simp))
          (C.pt_isTest_continuous _ (smoothConv_isTest φ hω))
        simpa only [wedgeRaw,C.unfrm_frmT] using H
      rw [← C.pt_ambOf_add hc.aestronglyMeasurable hw.aestronglyMeasurable,← C.pt_frmT_add,← smoothConv_d φ hω]
      congr 2
      exact (d_smulFun _ _ (hm.differentiable (by simp)) (fun k => ((smoothConv_isTest φ hω k).1).differentiable (by simp))).symm
    · exact (C.testGraph s p).isClosed_topologicalClosure.preimage F.continuous
  exact he hx

noncomputable def hatLiftScalar {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : C.wLp s p →L[ℂ] C.wLp s p) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) := (ContinuousLinearMap.id ℂ ℂ).prodMap P

noncomputable def hatConvGraphDefect {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P W : C.wLp s p →L[ℂ] C.wLp s p) : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inr ℂ ℂ _).comp
    (W.comp (ContinuousLinearMap.snd ℂ _ _) + ((ContinuousLinearMap.id ℂ ℂ).smulRight (C.oneW hz-P (C.oneW hz))).comp (ContinuousLinearMap.fst ℂ _ _))

theorem map_augmented_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E →L[ℂ] E)
    (x y e : E) (c : ℂ) : P x + (y+c • (e-P e))-c • e = P (x-c • e)+y := by
  rw [map_sub,map_smul,smul_sub]
  abel

theorem hatLiftScalar_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P W : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ x ∈ C.Edom s p, (P x.1,P x.2+W x.1) ∈ C.Edom s p) :
    CommutatorOn (C.Ehat s p) (C.hatLiftScalar P) (C.hatConvGraphDefect hz P W) := by
  intro x hx
  have h := (C.mem_Ehat_iff hz x).1 hx
  apply (C.mem_Ehat_iff hz _).2
  refine ⟨?_,?_⟩
  · change x.2.1+0 = 0
    exact (add_zero _).trans h.1
  have h' := hP _ h.2
  change (P x.1.2, P x.2.2 + (W x.1.2 + x.1.1 • (C.oneW hz-P (C.oneW hz))) - x.1.1 • C.oneW hz) ∈ C.Edom s p
  have he : (P x.1.2, P x.2.2 + (W x.1.2 + x.1.1 • (C.oneW hz-P (C.oneW hz))) - x.1.1 • C.oneW hz) =
      (P x.1.2, P (x.2.2-x.1.1 • C.oneW hz) + W x.1.2) :=
    Prod.ext rfl (map_augmented_snd P x.2.2 (W x.1.2) (C.oneW hz) x.1.1)
  exact he.symm ▸ h'

end Chart

end Bost.Lafforgue

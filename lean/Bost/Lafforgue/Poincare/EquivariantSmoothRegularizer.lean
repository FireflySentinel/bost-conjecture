module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvLimit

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

theorem cutConvOp_norm_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) :
    ‖C.cutConvOp hpt hA hm hmb hm0 φ hb‖ ≤ A.toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameDeriv_cut_bound {B R : ℝ} (_hB : 0 ≤ B) (_hR : 0 < R)
    (hb : ∀ x : V, ‖fderiv ℝ (GraphCutoff.cut R) x‖ ≤ B/R) (x : V) :
    ‖(fderiv ℝ (GraphCutoff.cut R) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B/R := by
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (C.norm_frame_symm_le x)) |>.trans (hb x)

theorem norm_wedgeMulOp_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D) :
    ‖C.wedgeMulOp (s := s) (p := p) β hβ hD hDb‖ ≤ Classical.choose C.wedgeField_bound * D := by
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  have hKD : 0 ≤ K*D := mul_nonneg hK hD
  let T := C.wedgeMulOp (s := s) (p := p) β hβ hD hDb
  apply opNorm_le_bound T hKD
  intro f
  apply C.th_norm_le_of_ae f (T f) hKD
  have h := C.wedgeMulOp_coe β hβ hD hDb f
  filter_upwards [h] with x hx
  rw [hx,← C.wedgeField_apply β x (f : C.Amb),norm_smul,norm_smul]
  have hw := ((Classical.choose_spec C.wedgeField_bound).2 β x).trans (mul_le_mul_of_nonneg_left (hDb x) hK)
  calc _ ≤ ‖wt s x‖ * ((K*D)*‖(f : C.Amb) x‖) :=
    mul_le_mul_of_nonneg_left (((C.wedgeField β x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem cutConvWedge_ambOf {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol)
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D)
    (hm1 : ∀ x, β x ≠ 0 → m x = 1) (ω : TForm V) (hω : ω.IsTest)
    (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (C.wedgeMulOp β hβ hD hDb (C.cutConvOp hpt hA hm hmb hm0 φ hb f) : C.Amb) =
      C.ambOf (C.frmT (TForm.wedge β (smoothConv φ ω))) := by
  have h := C.cutConvOp_ambOf hpt hA hm hmb hm0 φ hb f (C.pt_isTest_continuous ω hω) hf
  have hc := C.cutConvRaw_continuous hm φ (C.pt_isTest_continuous ω hω).locallyIntegrable
  exact (C.wedgeMulOp_ambOf β hβ hD hDb _ hc h).trans
    (congrArg C.ambOf (by rw [C.cutConvRaw_frmT,C.wedgeRaw_smulFun_frmT m β (smoothConv φ ω) hm1]))

theorem cutConvRaw_coe_of_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) (f : C.wLp s p) :
    ((C.cutConvOp hpt hA hm hmb hm0 φ hb f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb) :=
  C.cutConvLin_coe hpt hA hm hmb hm0 φ hb f

theorem exists_cutConv_graph_regularizer {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ φ : ContDiffBump (0:V), φ.rOut ≤ δ → ∃ P W : C.wLp s p →L[ℂ] C.wLp s p,
        ‖P‖ ≤ A ∧ ‖W‖ ≤ B/R ∧
        (∀ f : C.wLp s p, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut R) φ (f : C.Amb)) ∧
        CommutatorOn (C.Ehat s p) (C.hatLiftScalar P) (C.hatConvGraphDefect hz P W) := by
  obtain ⟨D,hD,hd⟩ := GraphCutoff.exists_norm_fderiv_cut_le (V := V)
  obtain ⟨A,hA,ha⟩ := C.chartConv_weighted_lintegral_bound
  let A' := A*ENNReal.ofReal (Real.exp |s|)
  let B := Classical.choose C.wedgeField_bound
  have hA' : A' ≠ ∞ := ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
  have hB : 0 ≤ B := (Classical.choose_spec C.wedgeField_bound).1
  refine ⟨A'.toReal,B*D*A'.toReal,ENNReal.toReal_nonneg,by positivity,fun R hR => ?_⟩
  obtain ⟨δ,hδ,hδ1,hφ⟩ := ha (4*R)
  refine ⟨δ,hδ,hδ1,fun φ hφ' => ?_⟩
  have hq : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hz.2.1 Fact.out
  have hb := hφ φ hφ' s p.toReal hq
  let m := GraphCutoff.cut (V := V) R
  let m' := GraphCutoff.cut (V := V) (2*R)
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m := GraphCutoff.contDiff_cut R
  have hm' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m' := GraphCutoff.contDiff_cut (2*R)
  have hm1 (x : V) : |m x| ≤ 1 := (abs_of_nonneg (GraphCutoff.cut_nonneg R x)).le.trans (GraphCutoff.cut_le_one R x)
  have hm1' (x : V) : |m' x| ≤ 1 := (abs_of_nonneg (GraphCutoff.cut_nonneg (2*R) x)).le.trans (GraphCutoff.cut_le_one (2*R) x)
  have hm0 (x : V) (hx : 4*R < ‖x‖) : m x = 0 := GraphCutoff.cut_eq_zero hR (by linarith)
  have hm0' (x : V) (hx : 4*R < ‖x‖) : m' x = 0 := GraphCutoff.cut_eq_zero (by positivity) (by linarith)
  have hβ (x : V) : ‖(fderiv ℝ m x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D/R :=
    C.frameDeriv_cut_bound hD hR (fun y => by rw [div_eq_mul_inv]; exact hd R hR y) x
  have hm'1 (x : V) (hx : fderiv ℝ m x ≠ 0) : m' x = 1 := by
    apply GraphCutoff.cut_eq_one (by positivity)
    exact le_of_not_gt (fun h => hx (GraphCutoff.fderiv_cut_eq_zero hR h))
  let P := C.cutConvOp hz.2.1 hA' hm.continuous hm1 hm0 φ hb
  let P' := C.cutConvOp hz.2.1 hA' hm'.continuous hm1' hm0' φ hb
  let U := C.wedgeMulOp (s := s) (p := p) (fderiv ℝ m) (hm.continuous_fderiv (by simp)) (div_nonneg hD hR.le) hβ
  let W := U.comp P'
  refine ⟨P,W,C.cutConvOp_norm_le _ _ _ _ _ _ _,?_,fun f => C.cutConvRaw_coe_of_mem _ _ _ _ _ _ _ f,?_⟩
  · calc ‖W‖ ≤ ‖U‖*‖P'‖ := opNorm_comp_le _ _
      _ ≤ (B*(D/R))*A'.toReal := mul_le_mul (C.norm_wedgeMulOp_le _ _ _ _)
        (C.cutConvOp_norm_le _ _ _ _ _ _ _) (norm_nonneg _) (mul_nonneg hB (div_nonneg hD hR.le))
      _ = _ := by ring
  · apply C.hatLiftScalar_graph hz P W
    apply C.scalarCutConv_operator_graph P W φ hm
    · intro ω hω f hf
      exact (C.cutConvOp_ambOf hz.2.1 hA' hm.continuous hm1 hm0 φ hb f (C.pt_isTest_continuous ω hω) hf).trans
        (congrArg C.ambOf (C.cutConvRaw_frmT m φ ω))
    · intro ω hω f hf
      exact C.cutConvWedge_ambOf hz.2.1 hA' hm'.continuous hm1' hm0' φ hb (fderiv ℝ m)
        (hm.continuous_fderiv (by simp)) (div_nonneg hD hR.le) hβ hm'1 ω hω f hf

end Chart

end Bost.Lafforgue

module

public import Bost.Lafforgue.Poincare.EquivariantRegularizerGraph
public import Bost.Lafforgue.Poincare.TransposeActions

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def cutConvAmb (R : ℝ) (φ : ContDiffBump (0:V)) (f : C.Amb) : C.Amb :=
  C.ambOf (C.cutConvRaw (GraphCutoff.cut R) φ f)

noncomputable def cutConvWedgeAmb (R : ℝ) (φ : ContDiffBump (0:V)) (f : C.Amb) : C.Amb :=
  C.ambOf (C.wedgeRaw (fderiv ℝ (GraphCutoff.cut R)) (C.cutConvRaw (GraphCutoff.cut (2*R)) φ f))

noncomputable def cutConvDerivAmb (R : ℝ) (φ : ContDiffBump (0:V)) (f : C.Amb) : C.Amb :=
  C.ambOf (C.cutConvDerivRaw (GraphCutoff.cut R) φ f)

noncomputable def hatCutConvAmb (R : ℝ) (φ : ContDiffBump (0:V)) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  (x.1,C.cutConvAmb R φ x.2)

noncomputable def hatCutConvD_Amb (R : ℝ) (φ : ContDiffBump (0:V)) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  (0,C.cutConvDerivAmb R φ x.2+C.cutConvWedgeAmb R φ x.2+x.1 • C.oneAmb)

noncomputable def hatCutConvRightD_Amb (R : ℝ) (φ : ContDiffBump (0:V)) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  (0,C.cutConvDerivAmb R φ x.2+x.1 • C.cutConvAmb R φ C.oneAmb)

theorem cutConvOp_amb_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) (f : C.wLp s p) :
    (C.cutConvOp hpt hA hm hmb hm0 φ hb f : C.Amb) = C.ambOf (C.cutConvRaw m φ (f : C.Amb)) := rfl

theorem cutConvWedge_amb_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P : C.wLp s p →L[ℂ] C.wLp s p) {m : V → ℝ} (hm : Continuous m)
    (φ : ContDiffBump (0:V))
    (hP : ∀ f, (P f : C.Amb) = C.ambOf (C.cutConvRaw m φ (f : C.Amb)))
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D) (f : C.wLp s p) :
    (C.wedgeMulOp β hβ hD hDb (P f) : C.Amb) = C.ambOf (C.wedgeRaw β (C.cutConvRaw m φ (f : C.Amb))) := by
  exact C.wedgeMulOp_ambOf β hβ hD hDb _ (C.cutConvRaw_continuous hm φ (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2)) (hP f)

structure CommonRegularizer (R : ℝ) (φ : ContDiffBump (0:V)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hz : C.region s p) (A B : ℝ) where
  P : C.wLp s p →L[ℂ] C.wLp s p
  W : C.wLp s p →L[ℂ] C.wLp s p
  L : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)
  norm_P : ‖P‖ ≤ A*Real.exp |s|
  norm_W : ‖W‖ ≤ B*Real.exp |s|/R
  raw_P : ∀ f, (P f : C.Amb) = C.cutConvAmb R φ f
  graph_L : ∀ x, (C.hatLiftScalar P x,L x) ∈ C.Ehat s p
  graph_R : ∀ x ∈ C.Ehat s p, C.hatLiftScalar P x.2 = (L-C.hatConvGraphDefect hz P W) x.1
  raw_L : ∀ x, C.hatEmbed s p (L x) = C.hatCutConvD_Amb R φ (C.hatEmbed s p x)
  raw_R : ∀ x, C.hatEmbed s p ((L-C.hatConvGraphDefect hz P W) x) = C.hatCutConvRightD_Amb R φ (C.hatEmbed s p x)

theorem cutConv_common_reg_exists :
    ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ φ : ContDiffBump (0:V), φ.rOut ≤ δ → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hz : C.region s p),
      Nonempty (C.CommonRegularizer R φ s p hz A.toReal B.toReal) := by
  rcases GraphCutoff.exists_norm_fderiv_cut_le (V := V) with ⟨D,hD,hd⟩
  obtain ⟨A,hA,ha⟩ := C.chartConv_weighted_lintegral_bound
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  refine ⟨A,ENNReal.ofReal (K*D)*A,hA,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,fun R hR => ?_⟩
  obtain ⟨δ,hδ,hδ1,hφ⟩ := ha (4*R)
  refine ⟨δ,hδ,hδ1,fun φ hφ' s p inst hz => ?_⟩
  have hq : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hz.2.1 Fact.out
  let A' := A*ENNReal.ofReal (Real.exp |s|)
  have hA' : A' ≠ ∞ := ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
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
  let U := C.cutConvDerivOp hz hm.continuous hm1 hm0 φ
  let W' := C.wedgeMulOp (s := s) (p := p) (fderiv ℝ m) (hm.continuous_fderiv (by simp)) (div_nonneg hD hR.le) hβ
  let W := W'.comp P'
  have hPnorm : ‖P‖ ≤ A.toReal*Real.exp |s| := by
    refine (C.cutConvOp_norm_le _ _ _ _ _ _ _).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hWnorm : ‖W‖ ≤ (ENNReal.ofReal (K*D)*A).toReal*Real.exp |s|/R := by
    calc ‖W‖ ≤ ‖W'‖*‖P'‖ := opNorm_comp_le _ _
      _ ≤ (K*(D/R))*A'.toReal := mul_le_mul (C.norm_wedgeMulOp_le _ _ _ _) (C.cutConvOp_norm_le _ _ _ _ _ _ _) (norm_nonneg _) (mul_nonneg hK (div_nonneg hD hR.le))
      _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK hD),ENNReal.toReal_ofReal (Real.exp_pos _).le]; ring
  have hPtest (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
      (P f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω))) :=
    (C.cutConvOp_ambOf hz.2.1 hA' hm.continuous hm1 hm0 φ hb f (C.pt_isTest_continuous ω hω) hf).trans
      (congrArg C.ambOf (C.cutConvRaw_frmT m φ ω))
  have hPW := C.scalarCutConv_operator_graph P W φ hm hPtest
    (fun ω hω f hf => C.cutConvWedge_ambOf hz.2.1 hA' hm'.continuous hm1' hm0' φ hb (fderiv ℝ m)
        (hm.continuous_fderiv (by simp)) (div_nonneg hD hR.le) hβ hm'1 ω hω f hf)
  have hU := C.cutConvDeriv_graph_right P U φ m hPtest (C.cutConvDerivOp_test hz hm.continuous hm1 hm0 φ)
  let L := C.hatConvGraphDeriv hz P U W
  refine ⟨⟨P,W,L,hPnorm,hWnorm,fun f => rfl,C.hatConvGraphDeriv_mem hz P U W
    (C.cutConvDeriv_graph_left hz.2.1 P U W hU hPW),C.hatConvGraphDeriv_right hz P U W hU,?_ ,?_⟩⟩
  · intro x
    apply Prod.ext
    · rfl
    · change ((U x.2+W x.2+x.1 • C.oneW hz : C.wLp s p) : C.Amb) =
        C.cutConvDerivAmb R φ x.2+C.cutConvWedgeAmb R φ x.2+x.1 • C.oneAmb
      rw [Submodule.coe_add,Submodule.coe_add,Submodule.coe_smul,C.coe_oneW,C.cutConvDerivOp_amb]
      have hW := C.cutConvWedge_amb_raw hz P' hm'.continuous φ (fun _ => rfl) (fderiv ℝ m)
        (hm.continuous_fderiv (by simp)) (div_nonneg hD hR.le) hβ x.2
      rw [show (W x.2 : C.Amb) = _ from hW]
      rfl
  · intro x
    apply Prod.ext
    · change (0:ℂ)-0=0; exact sub_zero _
    · change (((U x.2+W x.2+x.1 • C.oneW hz) - (W x.2+x.1 • (C.oneW hz-P (C.oneW hz))) : C.wLp s p) : C.Amb) = _
      have he : (U x.2+W x.2+x.1 • C.oneW hz) - (W x.2+x.1 • (C.oneW hz-P (C.oneW hz))) =
          U x.2+x.1 • P (C.oneW hz) := by rw [smul_sub]; abel
      rw [he,Submodule.coe_add,Submodule.coe_smul,C.cutConvDerivOp_amb]
      rfl

end Chart

end Bost.Lafforgue

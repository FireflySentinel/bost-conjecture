module

public import Bost.Lafforgue.Poincare.EquivariantConvDerivGraph
public import Bost.Lafforgue.Poincare.EquivariantRegularizerSequence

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

theorem cutConv_graph_regularizer_hasDeriv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} (hR : 0 < R) (φ : ContDiffBump (0:V)) (P W : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f : C.wLp s p, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut R) φ (f : C.Amb))
    (hG : CommutatorOn (C.Ehat s p) (C.hatLiftScalar P) (C.hatConvGraphDefect hz P W)) :
    ∃ L : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p),
      (∀ x, (C.hatLiftScalar P x,L x) ∈ C.Ehat s p) ∧
      ∀ x ∈ C.Ehat s p, C.hatLiftScalar P x.2 = (L-C.hatConvGraphDefect hz P W) x.1 := by
  let m := GraphCutoff.cut (V := V) R
  have hm : Continuous m := (GraphCutoff.contDiff_cut R).continuous
  have hmb (x : V) : |m x| ≤ 1 := (abs_of_nonneg (GraphCutoff.cut_nonneg _ x)).le.trans (GraphCutoff.cut_le_one _ x)
  have hm0 (x : V) (hx : 2*R < ‖x‖) : m x = 0 := GraphCutoff.cut_eq_zero hR hx.le
  let U := C.cutConvDerivOp hz hm hmb hm0 φ
  have hPtest (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
      (P f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω))) := by
    have hu := C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable
    rw [← hf] at hu
    have he : C.cutConvRaw m φ (f : C.Amb) = C.cutConvRaw m φ (C.frmT ω) := by
      unfold cutConvRaw
      rw [C.chartConvRaw_congr φ hu]
    have h := (hP f).trans (.of_forall fun x => congrFun he x)
    have hco := C.pt_coe_ambOf (C.cutConvRaw_continuous hm φ (C.pt_isTest_continuous ω hω).locallyIntegrable).aestronglyMeasurable
    exact (AEEqFun.ext (h.trans hco.symm)).trans (congrArg C.ambOf (C.cutConvRaw_frmT m φ ω))
  have hU := C.cutConvDeriv_graph_right P U φ m hPtest (C.cutConvDerivOp_test hz hm hmb hm0 φ)
  have hPW (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) : (P x.1,P x.2+W x.1) ∈ C.Edom s p := by
    let z : (ℂ × C.wLp s p) × (ℂ × C.wLp s p) := ((0,x.1),(0,x.2))
    have hz' : z ∈ C.Ehat s p := (C.mem_Ehat_iff hz _).2 ⟨rfl,by simpa [z] using hx⟩
    have h := (C.mem_Ehat_iff hz _).1 (hG z hz')
    simpa [z,hatLiftScalar,hatConvGraphDefect] using h.2
  refine ⟨C.hatConvGraphDeriv hz P U W,?_ ,C.hatConvGraphDeriv_right hz P U W hU⟩
  exact C.hatConvGraphDeriv_mem hz P U W (C.cutConvDeriv_graph_left hz.2.1 P U W hU hPW)

theorem norm_hatLiftScalar_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : C.wLp s p →L[ℂ] C.wLp s p) :
    ‖C.hatLiftScalar P‖ ≤ max 1 ‖P‖ := by
  refine opNorm_le_bound _ (le_max_of_le_left zero_le_one) fun x => ?_
  change max ‖x.1‖ ‖P x.2‖ ≤ max 1 ‖P‖ * ‖x‖
  apply max_le
  · calc ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
      _ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact (P.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left zero_le_one))

theorem norm_hatConvGraphDefect_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P W : C.wLp s p →L[ℂ] C.wLp s p) :
    ‖C.hatConvGraphDefect hz P W‖ ≤ ‖W‖+‖C.oneW hz-P (C.oneW hz)‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  change max ‖(0:ℂ)‖ ‖W x.2+x.1 • (C.oneW hz-P (C.oneW hz))‖ ≤ _
  rw [norm_zero,max_eq_right (norm_nonneg _)]
  calc _ ≤ ‖W x.2‖+‖x.1 • (C.oneW hz-P (C.oneW hz))‖ := norm_add_le _ _
    _ ≤ ‖W‖*‖x‖+‖x‖*‖C.oneW hz-P (C.oneW hz)‖ := by
      rw [norm_smul]
      exact add_le_add ((W.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    _ = _ := by ring

end Chart

end Bost.Lafforgue

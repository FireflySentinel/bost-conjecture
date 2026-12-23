module

public import Bost.Almost.DeRhamDualCoreApprox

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

theorem decay_div_nat_succ (a b : ℝ) : Tendsto (fun n : ℕ => (a/((n:ℝ)+1))*b) atTop (𝓝 0) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := (h0.const_mul a).mul_const b
  simp only [mul_zero,zero_mul] at h1
  exact h1.congr (fun n => by simp only [div_eq_mul_inv,one_mul])

include hp1 hpt in
theorem testDualGraphEmb_dense (hz : C.region s p) (hq : q ≠ ∞) :
    DenseRange (C.testDualGraphEmb (s := s) (p := p) (q := q)) := by
  obtain ⟨A,M,φ,J,hφ,hφ1,hStrong⟩ := C.exists_commonRegularizer_sequence hz
  let P (n : ℕ) := (J n).P
  let W (n : ℕ) := (J n).W
  have hP (n : ℕ) (f : C.wLp s p) : ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f.val := by
    change (((J n).P f : C.Amb) : V → Lam V) =ᵐ[C.vol] _
    rw [(J n).raw_P]
    exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable
  have hW (n : ℕ) (f : C.wLp s p) : ((W n f : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.wedgeRaw (fderiv ℝ (GraphCutoff.cut ((n:ℝ)+1))) (C.cutConvRaw (GraphCutoff.cut (2*((n:ℝ)+1))) (φ n) f.val) := by
    change (((J n).W f : C.Amb) : V → Lam V) =ᵐ[C.vol] _
    rw [C.commonRegularizer_raw_W hz (J n) f]
    exact C.pt_coe_ambOf (C.wedgeRaw_continuous ((GraphCutoff.contDiff_cut _).continuous_fderiv (by simp))
      (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2))).aestronglyMeasurable
  intro y
  let z (n : ℕ) : D := C.dualGraphRegularized (s := s) (p := p) (q := q) hp1 hpt (P n) (W n) (C.commonRegularizer_graph hz (J n)) y
  have hPt (f : C.wLp (-s) q) (n : ℕ) : ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (P n) f : C.Amb) = C.ambOf (C.frmT ω) :=
    C.formTranspose_cutConv_test hp1 hpt (GraphCutoff.contDiff_cut _).continuous
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hP n) hq f
  have hWt (f : C.wLp (-s) q) (n : ℕ) : ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n) f : C.Amb) = C.ambOf (C.frmT ω) :=
    C.formTranspose_cutConvWedge_test hp1 hpt (GraphCutoff.contDiff_cut _).continuous
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) ((GraphCutoff.contDiff_cut _).continuous_fderiv (by simp)) (W n) (hW n) hq f
  have htest (n : ℕ) : ∃ u : C.testDualCore, C.testDualGraphEmb (s := s) (p := p) (q := q) u = z n :=
    C.dualGraphRegularized_test hp1 hpt (P n) (W n) (C.commonRegularizer_graph hz (J n)) y (fun f => hPt f n) (fun f => hWt f n)
  have hPconv (f : C.wLp (-s) q) := C.formTranspose_sequence_strong hp1 hpt hq P φ hφ hφ1 (fun n => (J n).norm_P) hP f
  have hWconv : Tendsto (fun n => C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n) y.val.1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right ((C.formTranspose_norm (q := q) hp1 hpt (W n)).trans (J n).norm_W) (norm_nonneg _)))
    exact decay_div_nat_succ (M*Real.exp |s|) ‖y.val.1‖
  have hc : Tendsto z atTop (𝓝 y) := tendsto_subtype_rng.2 ((hPconv y.val.1).prodMk_nhds (by simpa only [sub_zero] using (hPconv y.val.2).sub hWconv))
  exact mem_closure_of_tendsto hc (.of_forall fun n => htest n)

end Bost.Lafforgue.Chart

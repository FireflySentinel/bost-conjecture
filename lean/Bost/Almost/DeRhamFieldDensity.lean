module

public import Bost.Almost.DeRhamDualDensity

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

structure PlainGraphRegularizer {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (R A B : ℝ) (e : X → Y) (rawP rawW : X → Y) where
  P : X →L[ℂ] X
  W : X →L[ℂ] X
  norm_P : ‖P‖ ≤ A
  norm_W : ‖W‖ ≤ B/R
  raw_P : ∀ f, e (P f) = rawP f
  raw_W : ∀ f, e (W f) = rawW f
  graph : ∀ x ∈ D, (P x.1,P x.2+W x.1) ∈ D

abbrev GraphRegularizer (R : ℝ) (φ : ContDiffBump (0:V)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (A B : ℝ) :=
  PlainGraphRegularizer (C.Edom s p) R (A*Real.exp |s|) (B*Real.exp |s|)
    (fun f : C.wLp s p => (f : C.Amb)) (fun f => C.cutConvAmb R φ f) (fun f => C.cutConvWedgeAmb R φ f)

structure RegularizerInput (R : ℝ) (φ : ContDiffBump (0:V)) (s : ℝ) (p : ℝ≥0∞) where
  A : ℝ≥0∞
  D : ℝ
  hR : 0 < R
  hD : 0 ≤ D
  hA : A ≠ ∞
  hpt : p ≠ ∞
  hd : ∀ x : V, ‖fderiv ℝ (GraphCutoff.cut R) x‖ ≤ D/R
  hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) (4*R), ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        (A*ENNReal.ofReal (Real.exp |s|))^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol

namespace RegularizerInput

variable {R : ℝ} {φ : ContDiffBump (0:V)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : C.RegularizerInput R φ s p)

abbrev m (R : ℝ) : V → ℝ := GraphCutoff.cut R

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fact (1 ≤ p)] in
theorem mSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m (V := V) R) := GraphCutoff.contDiff_cut R

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fact (1 ≤ p)] in
theorem mBound (R : ℝ) (x : V) : |m R x| ≤ 1 :=
  (abs_of_nonneg (GraphCutoff.cut_nonneg R x)).le.trans (GraphCutoff.cut_le_one R x)

omit [Fact (1 ≤ p)] in
include I in
theorem mZero (x : V) (hx : 4*R < ‖x‖) : m R x = 0 := GraphCutoff.cut_eq_zero I.hR (by linarith [I.hR])

omit [Fact (1 ≤ p)] in
include I in
theorem mZero' (x : V) (hx : 4*R < ‖x‖) : m (2*R) x = 0 := GraphCutoff.cut_eq_zero (by linarith [I.hR]) (by linarith)

omit [Fact (1 ≤ p)] in
theorem mDeriv (x : V) : ‖(fderiv ℝ (m R) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ I.D/R :=
  C.frameDeriv_cut_bound I.hD I.hR I.hd x

omit [Fact (1 ≤ p)] in
include I in
theorem mOne' (x : V) (hx : fderiv ℝ (m R) x ≠ 0) : m (2*R) x = 1 := by
  apply GraphCutoff.cut_eq_one (by linarith [I.hR])
  exact le_of_not_gt (fun h => hx (GraphCutoff.fderiv_cut_eq_zero I.hR h))

abbrev bound := I.A*ENNReal.ofReal (Real.exp |s|)

omit [Fact (1 ≤ p)] in
theorem bound_ne_top : I.bound C ≠ ∞ := ENNReal.mul_ne_top I.hA ENNReal.ofReal_ne_top

def P : C.wLp s p →L[ℂ] C.wLp s p := C.cutConvOp I.hpt (I.bound_ne_top C)
  (mSmooth (V := V) (R := R)).continuous (mBound R) (I.mZero C) φ I.hb

def P' : C.wLp s p →L[ℂ] C.wLp s p := C.cutConvOp I.hpt (I.bound_ne_top C)
  (mSmooth (V := V) (R := 2*R)).continuous (mBound (2*R)) (I.mZero' C) φ I.hb

def wedge : C.wLp s p →L[ℂ] C.wLp s p := C.wedgeMulOp (fderiv ℝ (m R))
    ((mSmooth (V := V) (R := R)).continuous_fderiv (by simp)) (div_nonneg I.hD I.hR.le) (I.mDeriv C)

def W : C.wLp s p →L[ℂ] C.wLp s p := (I.wedge C).comp (I.P' C)

theorem P_norm : ‖I.P C‖ ≤ I.A.toReal*Real.exp |s| := by
  exact (C.cutConvOp_norm_le _ _ _ _ _ _ _).trans_eq (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le])

theorem P'_norm : ‖I.P' C‖ ≤ (I.bound C).toReal := C.cutConvOp_norm_le _ _ _ _ _ _ _

theorem W_norm : ‖I.W C‖ ≤ (ENNReal.ofReal ((Classical.choose C.wedgeField_bound)*I.D)*I.A).toReal*Real.exp |s|/R := by
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  calc ‖I.W C‖ ≤ ‖I.wedge C‖*‖I.P' C‖ := opNorm_comp_le _ _
    _ ≤ (K*(I.D/R))*(I.bound C).toReal := mul_le_mul (C.norm_wedgeMulOp_le _ _ _ _) (I.P'_norm C) (norm_nonneg _) (mul_nonneg hK (div_nonneg I.hD I.hR.le))
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK I.hD),ENNReal.toReal_ofReal (Real.exp_pos _).le]; ring

theorem P_test (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (I.P C f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun (m R) (smoothConv φ ω))) :=
  (C.cutConvOp_ambOf _ _ _ _ _ _ _ f (C.pt_isTest_continuous ω hω) hf).trans
    (congrArg C.ambOf (C.cutConvRaw_frmT (m R) φ ω))

theorem P'_raw (f : C.wLp s p) :
    (I.P' C f : C.Amb) = C.ambOf (C.cutConvRaw (m (2*R)) φ (f : C.Amb)) := rfl

theorem P'_test (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (I.P' C f : C.Amb) = C.ambOf (C.cutConvRaw (m (2*R)) φ (C.frmT ω)) :=
  C.cutConvOp_ambOf _ _ _ _ _ _ _ f (C.pt_isTest_continuous ω hω) hf

theorem wedge_ambOf (f : C.wLp s p) {u : V → Lam V} (hu : Continuous u) (hf : (f : C.Amb) = C.ambOf u) :
    (I.wedge C f : C.Amb) = C.ambOf (C.wedgeRaw (fderiv ℝ (m R)) u) :=
  C.wedgeMulOp_ambOf (fderiv ℝ (m R)) ((mSmooth (V := V) (R := R)).continuous_fderiv (by simp))
    (div_nonneg I.hD I.hR.le) (I.mDeriv C) f hu hf

include I in
theorem cutConv_continuous (f : C.wLp s p) : Continuous (C.cutConvRaw (m (2*R)) φ (f : C.Amb)) :=
  C.cutConvRaw_continuous (mSmooth (V := V) (R := 2*R)).continuous φ
    (C.locallyIntegrable_of_memLp_wt Fact.out I.hpt f.2)

theorem W_test (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (I.W C f : C.Amb) = C.ambOf (C.frmT (TForm.wedge (fderiv ℝ (m R)) (smoothConv φ ω))) := by
  let u := C.cutConvRaw (m (2*R)) φ (C.frmT ω)
  have hu : Continuous u := C.cutConvRaw_continuous (mSmooth (V := V) (R := 2*R)).continuous φ
    (C.pt_isTest_continuous ω hω).locallyIntegrable
  exact (I.wedge_ambOf C (I.P' C f) hu (I.P'_test C ω hω f hf)).trans
    (congrArg C.ambOf (by rw [show u = C.cutConvRaw (m (2*R)) φ (C.frmT ω) from rfl,C.cutConvRaw_frmT,C.wedgeRaw_smulFun_frmT (m (2*R)) (fderiv ℝ (m R)) (smoothConv φ ω) (I.mOne' C)]))

theorem W_raw (f : C.wLp s p) : (I.W C f : C.Amb) = C.cutConvWedgeAmb R φ f :=
  I.wedge_ambOf C (I.P' C f) (I.cutConv_continuous C f) (I.P'_raw C f)

def toGraphRegularizer : C.GraphRegularizer R φ s p I.A.toReal (ENNReal.ofReal ((Classical.choose C.wedgeField_bound)*I.D)*I.A).toReal :=
  ⟨I.P C,I.W C,I.P_norm C,I.W_norm C,fun _ => rfl,I.W_raw C,
    C.scalarCutConv_operator_graph (I.P C) (I.W C) φ (mSmooth (V := V) (R := R)) (I.P_test C) (I.W_test C)⟩

end RegularizerInput

set_option backward.isDefEq.respectTransparency false in
theorem graphRegularizer_exists :
    ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ φ : ContDiffBump (0:V), φ.rOut ≤ δ → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      Nonempty (C.GraphRegularizer R φ s p A.toReal B.toReal) := by
  rcases GraphCutoff.exists_norm_fderiv_cut_le (V := V) with ⟨D,hD,hd⟩
  obtain ⟨A,hA,ha⟩ := C.chartConv_weighted_lintegral_bound
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  refine ⟨A,ENNReal.ofReal (K*D)*A,hA,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,fun R hR => ?_⟩
  obtain ⟨δ,hδ,hδ1,hφ⟩ := ha (4*R)
  refine ⟨δ,hδ,hδ1,fun φ hφ' s p inst hpt => ?_⟩
  have hq : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt Fact.out
  let I : C.RegularizerInput R φ s p := ⟨A,D,hR,hD,hA,hpt,fun y => by rw [div_eq_mul_inv]; exact hd R hR y,hφ φ hφ' s p.toReal hq⟩
  exact ⟨I.toGraphRegularizer C⟩

section Sequence

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)

include hpt in
theorem exists_graphRegularizer_sequence :
    ∃ (A B : ℝ) (φ : ℕ → ContDiffBump (0:V)), ∃ (J : ∀ n : ℕ, C.GraphRegularizer ((n:ℝ)+1) (φ n) s p A B),
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧ (∀ n, (φ n).rOut ≤ 1) ∧
      ∀ f, Tendsto (fun n => (J n).P f) atTop (𝓝 f) := by
  obtain ⟨A,B,hA,hB,hreg⟩ := C.graphRegularizer_exists
  obtain ⟨D,hD,hlocal⟩ := C.chartConv_local_bound
  choose δ hδ hδ1 hδb using fun n : ℕ => hreg ((n:ℝ)+1) (by positivity)
  choose δ' hδ' hδ'1 hρ hloc using fun n : ℕ => hlocal (2*((n:ℝ)+1))
  let r := fun n : ℕ => min (min (δ n) (δ' n)) (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; exact lt_min (lt_min (hδ n) (hδ' n)) (by positivity)
  let φ : ℕ → ContDiffBump (0:V) := fun n => ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have hφδ (n : ℕ) : (φ n).rOut ≤ δ n := (min_le_left _ _).trans (min_le_left _ _)
  have hφδ' (n : ℕ) : (φ n).rOut ≤ δ' n := (min_le_left _ _).trans (min_le_right _ _)
  have hφ1 (n : ℕ) : (φ n).rOut ≤ 1 := (hφδ n).trans (hδ1 n)
  let J (n : ℕ) := (hδb n (φ n) (hφδ n) s p hpt).some
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (φ n).rOut_pos.le) (fun n => show r n ≤ 1/((n:ℝ)+1) from min_le_right _ _)
    exact ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr (fun n => by rw [one_div]; rfl)
  refine ⟨A.toReal,B.toReal,φ,J,hφ,hφ1,?_⟩
  have hP : ∀ n f, (((J n).P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb) := by
    intro n f
    rw [(J n).raw_P f]
    exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable
  apply C.cutConv_sequence_strong hpt (fun n => (J n).P) φ hφ hφ1 (fun n => (J n).norm_P) ENNReal.toReal_nonneg hP
  intro n f E hE hf x
  exact C.cutConvRaw_norm_of_bounded hE hf hD (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg _ x)).le.trans (GraphCutoff.cut_le_one _ x))
    (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (hloc n (φ n) (hφδ' n) f) x

end Sequence

section Dual

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)

local notation "D" => C.EdomDual (s := s) (p := p) (q := q)

include hp1 hpt in
theorem testDualGraphEmb_dense_all (hq : q ≠ ∞) :
    DenseRange (C.testDualGraphEmb (s := s) (p := p) (q := q)) := by
  have hseq := C.exists_graphRegularizer_sequence (s := s) (p := p) hpt
  rcases hseq with ⟨A,M,φ,J,hφ,hφ1,hStrong⟩
  let P (n : ℕ) := (J n).P
  let W (n : ℕ) := (J n).W
  have hP (n : ℕ) (f : C.wLp s p) : ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f.val := by
    change (((J n).P f : C.Amb) : V → Lam V) =ᵐ[C.vol] _
    rw [(J n).raw_P]
    exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable
  have hW (n : ℕ) (f : C.wLp s p) : ((W n f : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.wedgeRaw (fderiv ℝ (GraphCutoff.cut ((n:ℝ)+1))) (C.cutConvRaw (GraphCutoff.cut (2*((n:ℝ)+1))) (φ n) f.val) := by
    change (((J n).W f : C.Amb) : V → Lam V) =ᵐ[C.vol] _
    rw [(J n).raw_W f]
    exact C.pt_coe_ambOf (C.wedgeRaw_continuous ((GraphCutoff.contDiff_cut _).continuous_fderiv (by simp))
      (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2))).aestronglyMeasurable
  intro y
  let z (n : ℕ) : D := C.dualGraphRegularized (s := s) (p := p) (q := q) hp1 hpt (P n) (W n) ((J n).graph) y
  have hPt (f : C.wLp (-s) q) (n : ℕ) : ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (P n) f : C.Amb) = C.ambOf (C.frmT ω) :=
    C.formTranspose_cutConv_test hp1 hpt (GraphCutoff.contDiff_cut _).continuous
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hP n) hq f
  have hWt (f : C.wLp (-s) q) (n : ℕ) : ∃ ω : TForm V, ω.IsTest ∧ (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n) f : C.Amb) = C.ambOf (C.frmT ω) :=
    C.formTranspose_cutConvWedge_test hp1 hpt (GraphCutoff.contDiff_cut _).continuous
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) ((GraphCutoff.contDiff_cut _).continuous_fderiv (by simp)) (W n) (hW n) hq f
  have htest (n : ℕ) : ∃ u : C.testDualCore, C.testDualGraphEmb (s := s) (p := p) (q := q) u = z n :=
    C.dualGraphRegularized_test hp1 hpt (P n) (W n) ((J n).graph) y (fun f => hPt f n) (fun f => hWt f n)
  have hPconv (f : C.wLp (-s) q) := C.formTranspose_sequence_strong hp1 hpt hq P φ hφ hφ1 (fun n => (J n).norm_P) hP f
  have hWconv : Tendsto (fun n => C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n) y.val.1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (C.formTranspose (s := s) (p := p) (q := q) hp1 hpt (W n)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right ((C.formTranspose_norm (q := q) hp1 hpt (W n)).trans (J n).norm_W) (norm_nonneg _)))
    exact decay_div_nat_succ (M*Real.exp |s|) ‖y.val.1‖
  have hc : Tendsto z atTop (𝓝 y) := tendsto_subtype_rng.2 ((hPconv y.val.1).prodMk_nhds (by simpa only [sub_zero] using (hPconv y.val.2).sub hWconv))
  exact mem_closure_of_tendsto hc (.of_forall fun n => htest n)

end Dual

end Bost.Lafforgue.Chart

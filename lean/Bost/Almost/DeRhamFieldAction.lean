module

public import Bost.Almost.DeRhamDualField
public import Bost.Almost.FieldCovariance
public import Bost.Almost.UnaugmentedCovariance

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

theorem uniform_act_numeric (c W ε : ℝ) (hc : 0 ≤ c) (hW : 0 < W) (hε : 0 < ε) :
    c*(W*(ε/((c+1)*W))) ≤ ε := by
  have hc₁ : 0 < c+1 := by linarith
  have hd : 0 < ε/((c+1)*W) := div_pos hε (mul_pos hc₁ hW)
  calc
    _ ≤ (c+1)*(W*(ε/((c+1)*W))) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hW.le hd.le)
    _ = _ := by field_simp

theorem actRaw_diff_norm (ω : testFormSubmodule (V := V)) (g h : Q) (t : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ‖C.chartAct t p g (C.testFormWeighted ω)-C.chartAct t p h (C.testFormWeighted ω)‖ =
      (eLpNorm (fun x => wt t x • (C.actRaw g (C.frmT ω.val) x-C.actRaw h (C.frmT ω.val) x)) p C.vol).toReal := by
  rw [C.norm_wLp,Submodule.coe_sub]
  congr 1
  apply eLpNorm_congr_ae
  change (fun x => wt t x • ((C.actAmb g (C.ambOf (C.frmT ω.val))-C.actAmb h (C.ambOf (C.frmT ω.val)) : C.Amb) : V → Lam V) x) =ᵐ[C.vol] _
  filter_upwards [AEEqFun.coeFn_sub (C.actAmb g (C.ambOf (C.frmT ω.val))) (C.actAmb h (C.ambOf (C.frmT ω.val))),
    C.pt_ae_actAmb_test ω.val ω.property g,C.pt_ae_actAmb_test ω.val ω.property h] with x h₀ h₁ h₂
  rw [h₀,Pi.sub_apply,h₁,h₂]

omit [MeasurableSpace V] [BorelSpace V] in
theorem uniformWeightedAct_bound {r M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    {u : V → Lam V} (hsupp : Function.support u ⊆ Metric.closedBall 0 r)
    (hu : ∀ x, ‖u x‖ ≤ η) {t : ℝ} (ht : |t| ≤ M) (x : V) :
    ‖wt t x • u x‖ ≤ Real.exp (M*max 0 r)*η := by
  by_cases hx : x ∈ Metric.closedBall (0 : V) r
  · have hxr : ‖x‖ ≤ max 0 r := (show ‖x‖ ≤ r by simpa using hx).trans (le_max_right _ _)
    have htx : -t * ‖x‖ ≤ M*max 0 r :=
      (mul_le_mul_of_nonneg_right ((neg_le_abs t).trans ht) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hxr hM)
    have hw : ‖wt t x‖ ≤ Real.exp (M*max 0 r) := by
      rw [wt,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (norm_smul _ _).le.trans (mul_le_mul hw (hu x) (norm_nonneg _) (Real.exp_pos _).le)
  · rw [show u x = 0 from Function.notMem_support.mp (fun h => hx (hsupp h)),smul_zero,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le hη

theorem compactSupportedLp_bound {K : Set V} (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {u : V → Lam V} (hu : AEStronglyMeasurable u C.vol) (hsupp : Function.support u ⊆ K)
    {ε W : ℝ} (hε : 0 < ε) (hW : 0 < W)
    (hb : ∀ x, ‖u x‖ ≤ W*(ε/(((max 1 (C.vol K)).toReal+1)*W))) :
    (eLpNorm u p C.vol).toReal ≤ ε := by
  let c := max 1 (C.vol K)
  have hc : c ≠ ∞ := max_lt (by simp) hK.measure_lt_top |>.ne
  have hpReal : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc
    _ ≤ C.vol K ^ p.toReal⁻¹ * ENNReal.ofReal (W*(ε/((c.toReal+1)*W))) := C.pt_eLpNorm_le_bound hu hsupp hb
    _ ≤ c * ENNReal.ofReal (W*(ε/((c.toReal+1)*W))) := by
      rw [mul_comm (C.vol K ^ p.toReal⁻¹),mul_comm c]
      exact mul_le_mul_right (rpow_le_max_one (inv_nonneg.mpr ENNReal.toReal_nonneg) (inv_le_one_of_one_le₀ hpReal)) _
    _ = ENNReal.ofReal (c.toReal*(W*(ε/((c.toReal+1)*W)))) := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (uniform_act_numeric c.toReal W ε ENNReal.toReal_nonneg hW hε)

set_option backward.isDefEq.respectTransparency false in
theorem chartAct_test_uniform (ω : testFormSubmodule (V := V)) (g₀ : Q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 g₀, ∀ (t : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), |t| ≤ M → p ≠ ∞ →
      ‖C.chartAct t p g (C.testFormWeighted ω)-C.chartAct t p g₀ (C.testFormWeighted ω)‖ ≤ ε := by
  obtain ⟨R,hR⟩ := (C.pt_isTest_hasCompactSupport ω.val ω.property).isCompact.isBounded.subset_closedBall (0 : V)
  let r := ‖g₀ • (0 : V)‖+1+R
  let K := Metric.closedBall (0 : V) r
  have hK : IsCompact K := isCompact_closedBall _ _
  let c := max 1 (C.vol K)
  let W := Real.exp (M*max 0 r)
  have hW : 0 < W := Real.exp_pos _
  let η := ε/((c.toReal+1)*W)
  have hη : 0 < η := div_pos hε (mul_pos (by positivity) hW)
  have hg : Continuous fun g : Q => ‖g • (0 : V)‖ := C.orbitLength.continuous_toFun
  have hf := C.pt_isTest_continuous ω.val ω.property
  filter_upwards [(hg.tendsto g₀).eventually_lt_const (lt_add_one _),
    pt_unif_of_continuous (C.pt_continuous_actRaw hf) g₀ hK hη] with g hg1 hg2
  intro t p hp ht hpt
  let := hp
  let u : V → Lam V := fun x => C.actRaw g (C.frmT ω.val) x-C.actRaw g₀ (C.frmT ω.val) x
  have hzero (k : Q) (hk : ‖k • (0 : V)‖ < ‖g₀ • (0 : V)‖+1) (x : V) (hx : x ∉ K) := by
    apply C.pt_actRaw_eq_zero hR k x
    simp only [K,Metric.mem_closedBall,dist_zero_right,not_le] at hx
    dsimp only [r] at hx
    linarith
  have hsupp : Function.support u ⊆ K := by
    intro x hx
    by_contra hxK
    apply hx
    simp only [u,hzero g hg1 x hxK,hzero g₀ (lt_add_one _) x hxK,sub_self]
  have hbound (x : V) : ‖u x‖ ≤ η := by
    by_cases hx : x ∈ K
    · exact (hg2 x hx).le
    · rw [show u x = 0 from Function.notMem_support.mp (fun h => hx (hsupp h)),norm_zero]
      exact hη.le
  rw [C.actRaw_diff_norm]
  have hmeas : AEStronglyMeasurable (fun x => wt t x • u x) C.vol := (pt_continuous_wt t).aestronglyMeasurable.smul
    ((C.pt_aesm_actRaw g hf.aestronglyMeasurable).sub (C.pt_aesm_actRaw g₀ hf.aestronglyMeasurable))
  exact C.compactSupportedLp_bound hK hp.out hpt hmeas
    (fun x hx => hsupp (fun h => hx (by simp only [h,smul_zero]))) hε hW
    (fun x => uniformWeightedAct_bound hM hη.le hsupp hbound ht x)

def actTestForm (g : Q) (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨TForm.act g ω.val,C.pt_isTest_act g ω.val ω.property⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem actTestForm_derivative (g : Q) (ω : testFormSubmodule (V := V)) :
    testFormDerivative (C.actTestForm g ω) = C.actTestForm g (testFormDerivative ω) :=
  Subtype.ext (C.act_d g ω.val (fun k => (ω.property k).1)).symm

theorem chartAct_testFormWeighted (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) (ω : testFormSubmodule (V := V)) :
    C.chartAct s p g (C.testFormWeighted ω) = C.testFormWeighted (C.actTestForm g ω) :=
  Subtype.ext (C.pt_actAmb_ambOf_frmT g ω.val ω.property)

theorem testFormPairing_act (g : Q) (η ω : testFormSubmodule (V := V)) :
    C.testFormPairing (C.actTestForm g η) (C.actTestForm g ω) = C.testFormPairing η ω := by
  let B := C.formBilinear (s := 0) (p := 2) (q := 2)
  let y := C.testFormWeighted (s := -0) (p := 2) η
  let x := C.testFormWeighted (s := 0) (p := 2) ω
  have h := (C.formBilinear_act (s := 0) (p := 2) (q := 2) g y (C.chartAct 0 2 g x)).trans
    (congrArg (B y) ((C.chartActEquiv 0 2 g).symm_apply_apply x))
  have h₁ := C.chartAct_testFormWeighted (-0) 2 g η
  have h₂ := C.chartAct_testFormWeighted 0 2 g ω
  exact (congrArg₂ (fun u v => B u v) h₁ h₂).symm.trans h

omit [MeasurableSpace V] [BorelSpace V] in
theorem actTestForm_cancel (g : Q) (ω : testFormSubmodule (V := V)) :
    C.actTestForm g (C.actTestForm g⁻¹ ω) = ω := by
  apply Subtype.ext
  change TForm.act g (TForm.act g⁻¹ ω.val) = ω.val
  rw [C.pt_act_mul,mul_inv_cancel,pt_act_one]

def actTestDual (g : Q) (y : C.testDualCore) : C.testDualCore :=
  ⟨(C.actTestForm g y.val.1,C.actTestForm g y.val.2),fun x => by
    have h := y.property (C.actTestForm g⁻¹ x)
    change C.testFormPairing y.val.2 (C.actTestForm g⁻¹ x) =
      C.testFormPairing y.val.1 (testFormDerivative (C.actTestForm g⁻¹ x)) at h
    rw [C.actTestForm_derivative] at h
    change C.testFormPairing (C.actTestForm g y.val.2) x =
      C.testFormPairing (C.actTestForm g y.val.1) (testFormDerivative x)
    exact ((congrArg (C.testFormPairing (C.actTestForm g y.val.2)) (C.actTestForm_cancel g x)).symm.trans
      (C.testFormPairing_act g y.val.2 (C.actTestForm g⁻¹ x))).trans (h.trans
      ((C.testFormPairing_act g y.val.1 (C.actTestForm g⁻¹ (testFormDerivative x))).symm.trans
        (congrArg (C.testFormPairing (C.actTestForm g y.val.1)) (C.actTestForm_cancel g _))))⟩


section Fiber

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

def deRhamRightActionAt (hs : 0 ≤ s) (hp : p ≠ ∞) :
    WeightedAction (𝕜 := ℂ) (C.graphLength (s := s)) (C.Edom s p) :=
  diagInvariantAction (C.formWeightedAction s p hp) (C.Edom s p) (C.actOp_mem_Edom hs)

def deRhamLeftActionAt (hs : 0 ≤ s) (hq : q ≠ ∞) :
    WeightedAction (𝕜 := ℂ) (C.graphLength (s := s)) (C.EdomDual (s := s) (p := p) (q := q)) :=
  (diagInvariantAction (C.formWeightedAction (-s) q hq) (C.EdomDual (s := s) (p := p) (q := q))
    (fun g => pairingDualGraph_invariant (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p)
      (C.chartAct (-s) q g) (C.chartAct s p g⁻¹) (C.formBilinear_act g) (C.actOp_mem_Edom hs g⁻¹))).enlargeLength
    (fun g => by change |-s| * C.orbitLength g ≤ |s| * C.orbitLength g; rw [abs_neg])

theorem deRhamRightActionAt_core (hs : 0 ≤ s) (hp : p ≠ ∞) (g : Q) (ω : testFormSubmodule (V := V)) :
    (C.deRhamRightActionAt hs hp).action g (C.testFormGraphEmb ω) = C.testFormGraphEmb (C.actTestForm g ω) := by
  apply Subtype.ext
  refine Prod.ext (C.chartAct_testFormWeighted s p g ω) ?_
  change C.chartAct s p g (C.testFormWeighted (testFormDerivative ω)) =
    C.testFormWeighted (testFormDerivative (C.actTestForm g ω))
  rw [C.actTestForm_derivative]
  exact C.chartAct_testFormWeighted s p g (testFormDerivative ω)

theorem deRhamLeftActionAt_core (hs : 0 ≤ s) (hq : q ≠ ∞) (g : Q) (y : C.testDualCore) :
    (C.deRhamLeftActionAt (p := p) hs hq).action g (C.testDualGraphEmb y) = C.testDualGraphEmb (C.actTestDual g y) :=
  Subtype.ext (Prod.ext (C.chartAct_testFormWeighted (-s) q g y.val.1) (C.chartAct_testFormWeighted (-s) q g y.val.2))

end Fiber

section Field

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (ρ σ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hσ : Continuous σ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] [∀ z, Fact (1 ≤ ENNReal.ofReal (σ z).2.val)]
  [∀ z, (ENNReal.ofReal (ρ z).2.val).HolderConjugate (ENNReal.ofReal (σ z).2.val)]
  (hσρ : ∀ z, (σ z).1 = -(ρ z).1) {M : ℝ} (hM : 0 ≤ M) (hρ₁ : ∀ z, 0 ≤ (ρ z).1)
  (hρ₂ : ∀ z, (ρ z).1 ≤ M)

local notation "P" => (C.deRhamFieldPair ρ σ hρ hσ hσρ)
local notation "L" => (C.orbitLength.scale M hM)

abbrev deRhamGrowthLower (z : Z) (g : Q) : C.graphLength (s := (ρ z).1) g ≤ L g := by
  change |(ρ z).1| * C.orbitLength g ≤ M*C.orbitLength g
  rw [abs_of_nonneg (hρ₁ z)]
  exact mul_le_mul_of_nonneg_right (hρ₂ z) (C.orbitLength.nonneg g)

def deRhamRightFieldAction : (P).R.ActionData L where
  fiber z := (C.deRhamRightActionAt (hρ₁ z) ENNReal.ofReal_ne_top).enlargeLength (C.deRhamGrowthLower ρ hM hρ₁ hρ₂ z)
  core g ω := ⟨C.actTestForm g ω,fun z => C.deRhamRightActionAt_core (hρ₁ z) ENNReal.ofReal_ne_top g ω⟩
  orbit ω g₀ ε hε := by
    filter_upwards [C.chartAct_test_uniform ω g₀ hM hε,C.chartAct_test_uniform (testFormDerivative ω) g₀ hM hε]
      with g h₁ h₂
    intro z
    have hz : |(ρ z).1| ≤ M := (abs_of_nonneg (hρ₁ z)).trans_le (hρ₂ z)
    change max
      ‖C.chartAct (ρ z).1 (ENNReal.ofReal (ρ z).2.val) g (C.testFormWeighted ω) -
        C.chartAct (ρ z).1 (ENNReal.ofReal (ρ z).2.val) g₀ (C.testFormWeighted ω)‖
      ‖C.chartAct (ρ z).1 (ENNReal.ofReal (ρ z).2.val) g (C.testFormWeighted (testFormDerivative ω)) -
        C.chartAct (ρ z).1 (ENNReal.ofReal (ρ z).2.val) g₀ (C.testFormWeighted (testFormDerivative ω))‖ ≤ ε
    exact max_le (h₁ _ _ inferInstance hz ENNReal.ofReal_ne_top) (h₂ _ _ inferInstance hz ENNReal.ofReal_ne_top)

def deRhamLeftFieldAction : (P).L.ActionData L where
  fiber z := (C.deRhamLeftActionAt (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)
    (hρ₁ z) ENNReal.ofReal_ne_top).enlargeLength (C.deRhamGrowthLower ρ hM hρ₁ hρ₂ z)
  core g y := ⟨C.actTestDual g y,fun z => C.deRhamLeftActionAt_core (hρ₁ z) ENNReal.ofReal_ne_top g y⟩
  orbit y g₀ ε hε := by
    filter_upwards [C.chartAct_test_uniform y.val.1 g₀ hM hε,C.chartAct_test_uniform y.val.2 g₀ hM hε]
      with g h₁ h₂
    intro z
    have hz : |-(ρ z).1| ≤ M := by rw [abs_neg,abs_of_nonneg (hρ₁ z)]; exact hρ₂ z
    change max
      ‖C.chartAct (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) g (C.testFormWeighted y.val.1) -
        C.chartAct (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) g₀ (C.testFormWeighted y.val.1)‖
      ‖C.chartAct (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) g (C.testFormWeighted y.val.2) -
        C.chartAct (-(ρ z).1) (ENNReal.ofReal (σ z).2.val) g₀ (C.testFormWeighted y.val.2)‖ ≤ ε
    exact max_le (h₁ _ _ inferInstance hz ENNReal.ofReal_ne_top) (h₂ _ _ inferInstance hz ENNReal.ofReal_ne_top)

def deRhamFieldAction : (P).ActionData L where
  left := C.deRhamLeftFieldAction ρ σ hρ hσ hσρ hM hρ₁ hρ₂
  right := C.deRhamRightFieldAction ρ σ hρ hσ hσρ hM hρ₁ hρ₂
  pairing z g y x := by
    let B := C.formBilinear (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)
    change B (C.chartAct (-(ρ z).1) _ g y.val.1) (C.chartAct (ρ z).1 _ g x.val.1) = B y.val.1 x.val.1
    exact (C.formBilinear_act g y.val.1 (C.chartAct (ρ z).1 _ g x.val.1)).trans
      (congrArg (B y.val.1) ((C.chartActEquiv (ρ z).1 _ g).symm_apply_apply x.val.1))

end Field

end Bost.Lafforgue.Chart

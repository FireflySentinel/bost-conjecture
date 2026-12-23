module

public import Bost.Almost.DiracCliffordCoreSmoothing
public import Bost.Almost.DiracCliffordSmoothingBounds
public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Lafforgue.Poincare.EquivariantDualConvLimit

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal Convolution

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance cliffordSmoothingLimitExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordSmoothingLimitReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

variable {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (hmc : HasCompactSupport m)

local notation "P" => C.coreSmoothing hm hmc
local notation "w" => (fun x : V => C.volumeDensity x*m x)

omit [MeasurableSpace V] [BorelSpace V] in
include hmc in
private theorem smoothingInput_compactSupport : HasCompactSupport w :=
  hmc.mono fun x hx h => hx (by change C.volumeDensity x*m x=0; rw [h,mul_zero])

include hm in
omit [MeasurableSpace V] [BorelSpace V] in
private theorem smoothingInput_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w :=
  C.volumeDensity_smooth.mul hm

include hm in
private theorem smoothingRaw_sub (φ : ContDiffBump (0:V)) (u v : L2) :
    C.coreSmoothingRaw m φ (fun x => u x-v x) =
      fun x => C.coreSmoothingRaw m φ u x-C.coreSmoothingRaw m φ v x := by
  funext x
  unfold coreSmoothingRaw
  change m x • bumpConv φ (fun y => w y • (u y-v y)) x =
    m x • bumpConv φ (fun y => w y • u y) x-m x • bumpConv φ (fun y => w y • v y) x
  rw [← smul_sub]
  congr 1
  simp only [bumpConv,convolution_lsmul_swap,smul_sub]
  exact integral_sub (bumpConv_integrable φ (C.smoothingInput_local m hm.continuous u) x)
    (bumpConv_integrable φ (C.smoothingInput_local m hm.continuous v) x)

theorem coreSmoothing_sub (φ : ContDiffBump (0:V)) (u v : L2) :
    P φ (u-v)=P φ u-P φ v := by
  have he := C.smoothing_raw_congr (m := m) φ (Lp.coeFn_sub u v)
  apply Lp.ext
  filter_upwards [C.coreSmoothing_coe hm hmc φ (u-v),C.coreSmoothing_coe hm hmc φ u,
    C.coreSmoothing_coe hm hmc φ v,Lp.coeFn_sub (P φ u) (P φ v)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃,congrFun he x]
  exact congrFun (C.smoothingRaw_sub hm φ u v) x

include hm in
private theorem coreSmoothingRaw_norm_bound (φ : ContDiffBump (0:V))
    (u : L2) (B D : ℝ) (hB : 0 ≤ B) (hmB : ∀ x, ‖m x‖ ≤ B)
    (hwD : ∀ x, ‖w x‖ ≤ D) (x : V) :
    ‖C.coreSmoothingRaw m φ u x‖ ≤ B*D*bumpConv φ (fun y => ‖u y‖) x := by
  have hu := ((Lp.memLp u).locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))).mono_measure C.volume_le_vol
  have h := bumpConv_norm_le_mul φ hu (C.smoothingInput_local m hm.continuous u) D (fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hwD y) (norm_nonneg _)) x
  unfold coreSmoothingRaw
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (hmB x) h (norm_nonneg _) hB

theorem coreSmoothing_uniform_norm (R δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hDensity : ∀ x y : V, ‖x‖ ≤ R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y)
    (hR : tsupport m ⊆ Metric.closedBall (0:V) R) :
    ∃ A ≥ 0, ∀ φ : ContDiffBump (0:V), φ.rOut ≤ δ → ∀ u : L2, ‖P φ u‖ ≤ A*‖u‖ := by
  obtain ⟨B,hB⟩ := hm.continuous.bounded_above_of_compact_support hmc
  obtain ⟨D,hD⟩ := (smoothingInput_smooth C hm).continuous.bounded_above_of_compact_support (smoothingInput_compactSupport C hmc)
  refine ⟨4*(|B| * |D|),by positivity,fun φ hφ u => ?_⟩
  refine C.local_bumpConv_double_bound hδ hδ1 hDensity φ φ hφ hφ u (P φ u) (|B| * |D|) (by positivity) ?_
  filter_upwards [C.coreSmoothing_coe hm hmc φ u] with x hx
  rw [hx]
  by_cases hr : ‖x‖ ≤ R
  · rw [ite_eq_left hr]
    exact (C.coreSmoothingRaw_norm_bound hm φ u |B| |D| (abs_nonneg _)
      (fun y => (hB y).trans (le_abs_self _)) (fun y => (hD y).trans (le_abs_self _)) x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (scalar_bumpConv_nonneg φ u x)) (by positivity))
  · rw [ite_eq_right hr,coreSmoothingRaw,image_eq_zero_of_notMem_tsupport (fun hx => hr (mem_closedBall_zero_iff.mp (hR hx))),
      zero_smul,norm_zero]

def coreSmoothingLimitMultiplier : C.SmoothRealMultiplier :=
  C.compactlySupportedRealMultiplier (fun x => m x*w x) (hm.mul (C.volumeDensity_smooth.mul hm))
    (hmc.mono fun x hx h => hx (by change m x*w x=0; rw [h,zero_mul]))

local notation "A" => C.smoothScalarHilbertOp (C.coreSmoothingLimitMultiplier hm hmc) 0

theorem coreSmoothingLimit_coe (u : L2) :
    (A u : V → H) =ᵐ[C.vol] fun x => (m x*w x) • u x := by
  filter_upwards [C.smoothScalarHilbertOp_coe (C.coreSmoothingLimitMultiplier hm hmc) 0 u] with x hx
  rw [hx]
  rfl

include hm in
private theorem coreSmoothingRaw_test_tendsto {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (f : V → H) (hf : Continuous f)
    (x : V) : Tendsto (fun n => C.coreSmoothingRaw m (φ n) f x) atTop (𝓝 ((m x*w x) • f x)) := by
  have hwf : Continuous (fun x => w x • f x) := ((smoothingInput_smooth C hm).continuous).smul hf
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure V)) hφ hwf x
  simpa only [smul_smul,coreSmoothingRaw] using h.const_smul (m x)

private theorem coreSmoothing_test_tendsto {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (ω : testFormSubmodule (V := V)) :
    Tendsto (fun n => P (φ n) (C.hilbertTestForm ω)) atTop (𝓝 (A (C.hilbertTestForm ω))) := by
  let f := C.frmT ω.val
  let u := C.hilbertTestForm ω
  let g := fun x => w x • f x
  have hf : Continuous f := C.pt_isTest_continuous ω.val ω.property
  have hg : Continuous g := (smoothingInput_smooth C hm).continuous.smul hf
  have hgc : HasCompactSupport g := (smoothingInput_compactSupport C hmc).mono fun x hx hz => hx (by
    change w x • f x = 0
    rw [hz,zero_smul])
  obtain ⟨B,hB⟩ := hm.continuous.bounded_above_of_compact_support hmc
  obtain ⟨D,hD⟩ := hg.bounded_above_of_compact_support hgc
  obtain ⟨R,hR⟩ := hmc.isCompact.isBounded.subset_closedBall (0:V)
  let K := Metric.closedBall (0:V) R
  let G : V → ℝ := K.indicator (fun _ => 2*|B| * |D|)
  let h := fun n x => C.coreSmoothingRaw m (φ n) f x-(m x*w x) • f x
  have hG : MemLp G 2 C.vol := memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (Or.inr ((isCompact_closedBall (0:V) R).measure_lt_top.ne))
  have hs : Tendsto (fun n => eLpNorm (h n) 2 C.vol) atTop (𝓝 0) := by
    apply GraphCutoff.tendsto_eLpNorm_of_dominated (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hG
    · intro n
      exact ((hm.continuous.smul (bumpConv_smooth (φ n) hg.locallyIntegrable).continuous).sub
        ((hm.continuous.mul (smoothingInput_smooth C hm).continuous).smul hf)).aestronglyMeasurable
    · intro n x
      by_cases hx : x ∈ K
      · rw [show G x = 2*|B| * |D| from indicator_of_mem hx _,Real.norm_of_nonneg (by positivity)]
        change ‖m x • bumpConv (φ n) g x - (m x*w x) • f x‖ ≤ _
        rw [← smul_smul,mul_assoc]
        apply (norm_sub_le _ _).trans
        rw [norm_smul,norm_smul]
        have hBx := (hB x).trans (le_abs_self B)
        have hDx := (hD x).trans (le_abs_self D)
        have hφx := normalizedConv_norm_le (φ n) hg (abs_nonneg D) (fun x => (hD x).trans (le_abs_self D)) x
        nlinarith [mul_le_mul hBx hDx (norm_nonneg _) (abs_nonneg _),mul_le_mul hBx hφx (norm_nonneg _) (abs_nonneg _)]
      · have hm0 : m x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hR hx')
        simp only [h,coreSmoothingRaw,hm0,zero_smul,zero_mul,sub_self,norm_zero]
        exact norm_nonneg _
    · intro x
      simpa only [h,sub_self] using (C.coreSmoothingRaw_test_tendsto hm hφ f hf x).sub_const ((m x*w x) • f x)
  have he (n : ℕ) : ‖P (φ n) u-A u‖=(eLpNorm (h n) 2 C.vol).toReal := by
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (P (φ n) u) (A u),C.coreSmoothing_coe hm hmc (φ n) u,
      C.coreSmoothingLimit_coe hm hmc u,C.hilbertTestForm_coe ω] with x hx h₁ h₂ h₃
    rw [hx,Pi.sub_apply,h₁,h₂,h₃,congrFun (C.smoothing_raw_congr (m := m) (φ n) (C.hilbertTestForm_coe ω)) x]
  have hlim := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hs
  rw [ENNReal.toReal_zero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hlim.congr fun n => (he n).symm)


private theorem strong_limit_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (hS : Dense S) (P₀ : ℕ → E → E) (T : E →L[ℂ] E) (B : ℝ) (hB : 0 ≤ B)
    (hLip : ∀ᶠ n in atTop, ∀ u v, ‖P₀ n u-P₀ n v‖ ≤ B*‖u-v‖)
    (hlim : ∀ u ∈ S, Tendsto (fun n => P₀ n u) atTop (𝓝 (T u))) (u : E) :
    Tendsto (fun n => P₀ n u) atTop (𝓝 (T u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(B+‖T‖+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (hS u) δ hδ
  have hdiff : ‖u-v‖ < δ := by simpa only [dist_eq_norm,norm_sub_rev] using hd
  filter_upwards [hLip,Metric.tendsto_nhds.mp (hlim v hv) (ε/2) (by positivity)] with n hn hnear
  rw [dist_eq_norm] at hnear ⊢
  calc
    _ = ‖(P₀ n u-P₀ n v)+(P₀ n v-T v)+(T v-T u)‖ := by congr 1; abel
    _ ≤ ‖P₀ n u-P₀ n v‖+‖P₀ n v-T v‖+‖T v-T u‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B*‖u-v‖+‖P₀ n v-T v‖+‖T‖*‖u-v‖ := by
      refine add_le_add (add_le_add (hn u v) le_rfl) ?_
      rw [← T.map_sub]
      rw [← norm_neg (u-v),neg_sub]
      exact T.le_opNorm _
    _ < ε := by
      have he : δ*(B+‖T‖+1)=ε/2 := by
        dsimp only [δ]
        field_simp
      have hb₁ := mul_le_mul_of_nonneg_left hdiff.le hB
      have hb₂ := mul_le_mul_of_nonneg_left hdiff.le (norm_nonneg T)
      nlinarith

theorem coreSmoothing_tendsto {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (u : L2) :
    Tendsto (fun n => P (φ n) u) atTop (𝓝 (A u)) := by
  obtain ⟨R,hR⟩ := hmc.isCompact.isBounded.subset_closedBall (0:V)
  obtain ⟨δ,hδ,hδ1,hδb⟩ := C.small_frame_density R
  obtain ⟨B,hB,hBn⟩ := C.coreSmoothing_uniform_norm hm hmc R δ hδ hδ1
    (fun x y hx hy => (hδb x y hx hy).2) hR
  have hsize : ∀ᶠ n in atTop, (φ n).rOut ≤ δ := by
    exact (hφ.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
  refine strong_limit_of_dense (Set.range C.hilbertTestForm) C.hilbertTestForm_dense
    (fun n => P (φ n)) A B hB ?_ ?_ u
  · filter_upwards [hsize] with n hn v v'
    rw [← C.coreSmoothing_sub hm hmc]
    exact hBn (φ n) hn (v-v')
  · rintro _ ⟨ω,rfl⟩
    exact C.coreSmoothing_test_tendsto hm hmc hφ ω

theorem coreSmoothing_tendsto_of_support {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (u : L2)
    (h : ∀ᵐ x ∂C.vol, u x ≠ 0 → m x*w x=1) : Tendsto (fun n => P (φ n) u) atTop (𝓝 u) := by
  have he : A u=u := by
    apply Lp.ext
    filter_upwards [C.coreSmoothingLimit_coe hm hmc u,h] with x hx h₁
    rw [hx]
    by_cases hu : u x=0
    · rw [hu,smul_zero]
    · rw [h₁ hu,one_smul]
  have ht := C.coreSmoothing_tendsto hm hmc hφ u
  rwa [he] at ht

end Bost.Lafforgue.Chart

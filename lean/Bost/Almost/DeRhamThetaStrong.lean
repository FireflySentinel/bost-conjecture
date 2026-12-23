module

public import Bost.Almost.DeRhamContractionUniform
public import Bost.Almost.DeRhamLeftJField
public import Bost.Analytic.CompactStrongDual

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

private theorem norm_eq_testWeightedNorm_ae {p : ℝ} (hp : 0 < p) {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {x : C.wLp s (ENNReal.ofReal p)}
    (f : V → Lam V) (hf : ((x : C.Amb) : V → Lam V) =ᵐ[C.vol] f) :
    ‖x‖ = C.testWeightedNorm f (s,⟨p,hp⟩) := by
  rw [C.norm_wLp]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae (hf.mono fun v hv => congrArg (wt s v • ·) hv)

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (a : Z → ℝ) (ha : Continuous a)
    (t p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q)]
    (hz : ∀ z, C.regionA t (a z) (ENNReal.ofReal p))

local notation "P" => ENNReal.ofReal p
local notation "Q₀" => ENNReal.ofReal q
local notation "X" => C.wLp t P
local notation "Y" => C.wLp (-t) Q₀
local notation "J" z => C.deRhamThetaJForm (t := t) (p := P) (a z)

include ha hp hz in
theorem deRhamThetaJForm_strong_continuous (x : X) : Continuous fun z => (J z) x := by
  let ρ : Z → ℝ × Ioi (0:ℝ) := fun _ => (t,⟨p,zero_lt_one.trans hp⟩)
  obtain ⟨M,hM,hN⟩ := C.uniform_JAop_field_bound ρ a continuous_const ha hz
  refine pt_continuous_of_dense (fun z x => (J z) x) (fun _ _ _ => map_sub _ _ _) _
    (C.dense_test (s := t) ENNReal.ofReal_ne_top) ?_ ?_ x
  · intro f hf z₀ ε hε
    obtain ⟨ω,hω,hf'⟩ := hf
    have he : f = C.testFormWeighted ⟨ω,hω⟩ := Subtype.ext hf'
    subst f
    have hlim := C.JAraw_test_diff_tendsto ρ a continuous_const ha (fun z => (hz z).2.2) ω hω z₀
    filter_upwards [hlim.eventually_lt_const hε] with z hz'
    have hraw := C.weightedRaw_sub_ae (C.deRhamThetaJForm_test_raw (hz z) ω hω)
      (C.deRhamThetaJForm_test_raw (hz z₀) ω hω)
    rw [C.norm_eq_testWeightedNorm_ae (zero_lt_one.trans hp) _ hraw]
    exact hz'
  · intro z₀
    exact ⟨M+1,by linarith,Eventually.of_forall fun z x =>
      ((J z).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        ((C.thetaRightJForm_norm_le (a z) M hM (hN z)).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _))⟩

include ha hp hq hz in
theorem deRhamThetaJTranspose_test_continuous (b : ℂ) (ω : TForm V) (hω : ω.IsTest) :
    Continuous (fun z => (C.JAtop t (a z) P Q₀ (b,C.testFormWeighted (s := -t) ⟨ω,hω⟩)).2) := by
  let y : ℂ × Y := (b,C.testFormWeighted ⟨ω,hω⟩)
  let R := C.deRhamLeftJRawSection (fun _ => t) a (fun _ => p) (fun _ => q)
    continuous_const ha continuous_const continuous_const (fun _ => hp) (fun _ => hq) hz
    (b,C.frmT ω) ⟨ω,hω,rfl⟩
  let T (z : Z) := (C.JAtop t (a z) P Q₀ y).2
  have hraw (z : Z) : ((T z : C.Amb) : V → Lam V) = R.raw z := by
    change ((T z : C.Amb) : V → Lam V) =
      ((C.JAtAmb t (a z) P Q₀ (C.hatEmbed (-t) Q₀ y)).2 : V → Lam V)
    rw [C.JAtAmb_apply]
    rfl
  refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(R.diff z₀).eventually_lt_const hε] with z hz'
  change Dist.dist (T z) (T z₀) < ε
  rw [dist_eq_norm,C.norm_eq_testWeightedNorm_ae (zero_lt_one.trans hq)
    (R.raw z-R.raw z₀) (C.weightedRaw_sub_ae (Eventually.of_forall (congrFun (hraw z)))
      (Eventually.of_forall (congrFun (hraw z₀))))]
  exact hz'

local notation "JT" z => C.formTranspose (q := Q₀) (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top (J z)

include ha hp hq hz in
theorem deRhamThetaJTranspose_strong_continuous (y : Y) :
    Continuous (fun z => (JT z) y) := by
  let ρ : Z → ℝ × Ioi (0:ℝ) := fun _ => (t,⟨p,zero_lt_one.trans hp⟩)
  obtain ⟨M,hM,hN⟩ := C.uniform_JAop_field_bound ρ a continuous_const ha hz
  refine pt_continuous_of_dense (fun z x => (JT z) x) (fun _ _ _ => map_sub _ _ _) _
    (C.dense_test (s := -t) ENNReal.ofReal_ne_top) ?_ ?_ y
  · intro f hf z₀ ε hε
    obtain ⟨ω,hω,hf'⟩ := hf
    have he : f = C.testFormWeighted ⟨ω,hω⟩ := Subtype.ext hf'
    subst f
    have h (z : Z) : (JT z) (C.testFormWeighted ⟨ω,hω⟩) =
        (C.JAtop t (a z) P Q₀ (0,C.testFormWeighted ⟨ω,hω⟩)).2 :=
      C.thetaLeftJForm_JAtop (hz z) _
    simpa only [h,dist_eq_norm] using Metric.tendsto_nhds.mp
      ((C.deRhamThetaJTranspose_test_continuous a ha t p q hp hq hz 0 ω hω).tendsto z₀) ε hε
  · intro z₀
    refine ⟨M+1,by linarith,Eventually.of_forall fun z x => ((JT z).le_opNorm x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((C.formTranspose_norm (ENNReal.one_lt_ofReal.mpr hp)
      ENNReal.ofReal_ne_top (J z)).trans ((C.thetaRightJForm_norm_le (a z) M hM (hN z)).trans
        (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)

include ha hp hq hz in
theorem deRhamThetaJForm_dual_strong_continuous (ℓ : StrongDual ℂ X) :
    Continuous (fun z => compactDualMap (J z) ℓ) := by
  obtain ⟨y,hy⟩ := C.formBilinear_surj (s := t) (p := P) (q := Q₀)
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top ℓ
  rw [← hy]
  let B := C.formBilinear (s := t) (p := P) (q := Q₀)
  have he (z : Z) : compactDualMap (J z) (B y) = B ((JT z) y) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (C.formTranspose_pair (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top (J z) y x).symm
  exact (B.continuous.comp (C.deRhamThetaJTranspose_strong_continuous a ha t p q hp hq hz y)).congr
    (fun z => (he z).symm)

include ha hp hq hz in
theorem deRhamThetaAugCoeff_continuous : Continuous (fun z => C.deRhamThetaAugCoeff (t := t) (p := P) (a z)) := by
  let u (z : Z) := (C.JAtop t (a z) P Q₀ (1,0)).2
  let B := C.formBilinear (s := t) (p := P) (q := Q₀)
  have hx : (C.testFormWeighted (s := -t) (p := Q₀) ⟨0,GraphCutoff.isTest_zero⟩ : Y) = 0 := by
    apply Subtype.ext
    change C.ambOf (C.frmT 0) = (0 : C.Amb)
    rw [C.frmT_zero,C.ambOf_zero]
  have hU : Continuous u := by
    simpa only [u,hx] using C.deRhamThetaJTranspose_test_continuous a ha t p q hp hq hz 1 0 GraphCutoff.isTest_zero
  have he (z : Z) : B (u z) = C.deRhamThetaAugCoeff (a z) := by
    apply ContinuousLinearMap.ext
    intro x
    have h := C.JAtop_pair (q := Q₀) (hz z) (1,0) (0,x)
    rw [← C.scalarAugmentedPairing_eq (s := t) (p := P) (q := Q₀),
      ← C.scalarAugmentedPairing_eq (s := t) (p := P) (q := Q₀)] at h
    simp only [scalarAugmentPairing_apply,one_mul,mul_zero,zero_add,map_zero,_root_.zero_apply,add_zero] at h
    exact h
  exact (B.continuous.comp hU).congr he

omit [CompactSpace Z] in
include ha hp in
theorem deRhamThetaOne_continuous : Continuous (fun z => C.deRhamThetaOne (a z) (hz z)) := by
  let ρ : Z → ℝ × Ioi (0:ℝ) := fun _ => (t,⟨p,zero_lt_one.trans hp⟩)
  let R := C.rawThetaOneSection ρ a continuous_const ha (fun z => (hz z).2.2)
  refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(R.diff z₀).eventually_lt_const hε] with z hz'
  rw [dist_eq_norm,C.norm_eq_testWeightedNorm_ae (zero_lt_one.trans hp) _
    (C.weightedRaw_sub_ae (C.deRhamThetaOne_coe (hz z)) (C.deRhamThetaOne_coe (hz z₀)))]
  exact hz'

end Bost.Lafforgue.Chart

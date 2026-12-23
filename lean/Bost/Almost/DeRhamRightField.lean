module

public import Bost.Almost.DeRhamRightFieldRaw
public import Bost.Almost.DeRhamFieldDifferential

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeForm_isTest {ω : TForm V} (hω : ω.IsTest) : (rhoWedgeForm ω).IsTest := by
  have hs := TForm.smooth_wedge_wa ((Chart.contDiff_rhoP (V := V)).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)) (fun k => (hω k).1)
  intro k
  refine ⟨hs k,?_⟩
  cases k with
  | zero => change HasCompactSupport (fun _ : V => (0 : Alt V 0)); exact HasCompactSupport.zero
  | succ k =>
    apply HasCompactSupport.of_support_subset_isCompact (hω k).2.isCompact
    intro x hx
    apply subset_tsupport
    intro h
    apply hx
    change wedge1 (fderiv ℝ rhoP x) (ω k x) = 0
    rw [h,wedge1_zero_right]

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (ρ : Z → ℝ × Ioi (0:ℝ)) (α : Z → ℝ) (hρ : Continuous ρ) (hα : Continuous α)
    (hz : ∀ z, C.regionA (ρ z).1 (α z) (ENNReal.ofReal (ρ z).2.val))
    [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

abbrev rightThetaRegion (z : Z) : C.region ((ρ z).1+α z) (ENNReal.ofReal (ρ z).2.val) := (hz z).2.2

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Z] [CompactSpace Z] [∀ (z : Z), Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] in
include hz in
theorem rightExponent_one_le (z : Z) : 1 ≤ (ρ z).2.val := (ENNReal.one_lt_ofReal.mp (hz z).2.2.1).le

def rawRightJFirst (ω : TForm V) (hω : ω.IsTest) : C.WeightedRawSection ρ :=
  C.rawJTestSection ρ α hρ hα (C.rightThetaRegion ρ α hz) ω hω

def rawRightJSecond (ω : TForm V) (hω : ω.IsTest) : C.WeightedRawSection ρ :=
  let A := C.rawTestSection ρ ω hω
  let Jd := C.rawRightJFirst ρ α hρ hα hz ω.d (GraphCutoff.isTest_d hω)
  let JW := C.rawRightJFirst ρ α hρ hα hz (rhoWedgeForm ω) (rhoWedgeForm_isTest hω)
  let J := C.rawRightJFirst ρ α hρ hα hz ω hω
  let h := C.rightExponent_one_le ρ α hz
  let P := C.rawThetaOneSection ρ α hρ hα (C.rightThetaRegion ρ α hz)
  let ℓ := fun z => (C.JAraw (α z) (0,C.frmT ω)).1
  let W := J.pointMap (C.wedgeField (fderiv ℝ rhoP))
    (C.wedgeField_continuous ((Chart.contDiff_rhoP (V := V)).continuous_fderiv (by simp)))
    C.rhoWedgeBound_nonneg (fun x => ((Classical.choose_spec C.wedgeField_bound).2 _ x).trans
      (by rw [← mul_one C.rhoWedgeBound]; exact mul_le_mul_of_nonneg_left (C.rhoDerivative_frame_bound x) C.rhoWedgeBound_nonneg)) hρ
  let hα' := Complex.continuous_ofReal.comp hα
  (((A.sub Jd hρ h).sub (JW.smul (fun z => (α z : ℂ)) hα' hρ h) hρ h).sub
    (P.smul ℓ (C.continuous_rawAugCoefficient ρ α hρ hα (C.rightThetaRegion ρ α hz) ω hω) hρ h) hρ h).sub
    (W.smul (fun z => (α z : ℂ)) hα' hρ h) hρ h

section Readout

variable {t a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : C.regionA t a p)

include h in
theorem deRhamThetaJForm_test_raw (ω : TForm V) (hω : ω.IsTest) :
    ((C.deRhamThetaJForm a (C.testFormWeighted (s := t) (p := p) ⟨ω,hω⟩) : C.Amb) : V → Lam V)
      =ᵐ[C.vol] (C.JAraw a (0,C.frmT ω)).2 := by
  have he := C.deRhamThetaJForm_raw a h (C.testFormWeighted (s := t) (p := p) ⟨ω,hω⟩)
  change _ = (C.JAAmb a (0,C.ambOf (C.frmT ω))).2 at he
  rw [C.JAAmb_ambOf_raw h 0 (C.pt_test_memLp ω hω _ _)] at he
  rw [he]
  exact C.pt_coe_ambOf (C.aesm_of_memLp_wt (C.JAraw_memLp_region h.2.2 0 (C.pt_test_memLp ω hω _ _)))

include h in
theorem deRhamThetaAugCoeff_test_raw (ω : TForm V) (hω : ω.IsTest) :
    C.deRhamThetaAugCoeff a (C.testFormWeighted (s := t) (p := p) ⟨ω,hω⟩) = (C.JAraw a (0,C.frmT ω)).1 := by
  have he := C.deRhamThetaAugCoeff_raw a h (C.testFormWeighted (s := t) (p := p) ⟨ω,hω⟩)
  change _ = (C.JAAmb a (0,C.ambOf (C.frmT ω))).1 at he
  rwa [C.JAAmb_ambOf_raw h 0 (C.pt_test_memLp ω hω _ _)] at he

theorem deRhamThetaOne_coe :
    ((C.deRhamThetaOne a h : C.Amb) : V → Lam V) =ᵐ[C.vol] thetaRaw a (C.oneAmb : V → Lam V) :=
  C.th_coe_thetaAmb a C.oneAmb

end Readout

end Bost.Lafforgue.Chart

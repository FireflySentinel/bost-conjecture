module

public import Bost.Almost.DiracCliffordFirstOrderBound
public import Bost.Almost.DiracCliffordCoreCoefficients
public import Bost.Almost.DiracCliffordCoreSmoothing

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap LinearPMap Bost.Lafforgue
open scoped ENNReal Convolution InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "I" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
local notation "Test" => testFormSubmodule (V := V)
local instance cliffordCoreDefectExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordCoreDefectReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordCoreDefectTower : IsScalarTower ℝ ℂ H := complex_restrictScalars_tower (E := H)
local instance cliffordCoreDefectInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordCoreDefectComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local notation "u" => C.hilbertTestForm
local notation "v" => (fun ω : Test => u (testFormDerivative ω)+u (C.hilbertTestCodifferential ω))
local notation "m" => C.coreSmoothingWeight
local notation "w" => (fun R (y : V) => C.volumeDensity y*m R y)
local notation "A" => C.coreSmoothingPrincipal
local notation "L" => C.coreSmoothingLower

def coreDiracRaw (f : V → H) (x : V) : H :=
  (∑ i : I, C.localDiracPrincipal i x (fderiv ℝ f x (e i)))+C.localDiracLower x (f x)

theorem coreDirac_test_coe (ω : Test) : (v ω : V → H) =ᵐ[C.vol] C.coreDiracRaw (C.frmT ω.val) := by
  filter_upwards [C.hilbertTestForm_coe (testFormDerivative ω),C.hilbertTestForm_coe (C.hilbertTestCodifferential ω),
    Lp.coeFn_add (u (testFormDerivative ω)) (u (C.hilbertTestCodifferential ω))] with x h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,h₂]
  exact C.framedDiracFormula ω x

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coreDiracRaw_eq {R : ℝ} (hR : 0 < R) {x : V} (hx : ‖x‖ ≤ 2*R) (f : V → H) :
    firstOrderRaw e (A R) (L R) f x = C.coreDiracRaw f x := by
  unfold firstOrderRaw coreDiracRaw
  rw [C.coreSmoothingLower_eq hR hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact C.coreSmoothingPrincipal_eq hR i hx _

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coreDiracRaw_weighted_eq {R : ℝ} (hR : 0 < R) (f : V → H) :
    (fun x => w R x • firstOrderRaw e (A R) (L R) f x) = fun x => w R x • C.coreDiracRaw f x := by
  funext x
  by_cases hx : ‖x‖ ≤ 2*R
  · rw [C.coreDiracRaw_eq hR hx]
  · have h := C.coreSmoothingWeight_outside hR (le_of_lt (lt_of_not_ge hx))
    change (C.volumeDensity x*m R x) • _ = (C.volumeDensity x*m R x) • _
    rw [h,mul_zero,zero_smul,zero_smul]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coreWeightInput_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (w R) :=
  (C.coreSmoothingWeight_compact hR).mono fun x hx hz => hx (by change C.volumeDensity x*m R x=0; rw [hz,mul_zero])

theorem convNorm_congr (φ : ContDiffBump (0:V)) {f g : V → H}
    (h : f =ᵐ[C.vol] g) (x : V) : bumpConv φ (fun y => ‖f y‖) x = bumpConv φ (fun y => ‖g y‖) x := by
  change (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖f y‖)) x =
    (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖g y‖)) x
  rw [convolution_lsmul_swap,convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono C.volume_le_vol)] with y hy
  rw [hy]

theorem coreSmoothing_test_defect_bound {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hDensity : ∀ x y : V, ‖x‖ ≤ 2*R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r (hr : 0 < r), 4*r ≤ δ → ∀ ω : Test,
      let φ := GraphCutoff.scaledBump (V := V) r hr
      let hm := C.coreSmoothingWeight_smooth R
      let hmc := C.coreSmoothingWeight_compact hR
      ‖v (C.coreSmoothingTest hm hmc φ (u ω)) - C.coreSmoothing hm hmc φ (v ω)‖ ≤ K*‖u ω‖ := by
  let hm := C.coreSmoothingWeight_smooth R
  let hmc := C.coreSmoothingWeight_compact hR
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w R) := C.volumeDensity_smooth.mul hm
  obtain ⟨K,hK,hKb⟩ := firstOrderSmoothing_bound (E := H) (fun i : I => e i)
    (fun i => ((e).norm_eq_one i).le)
    (A R) (C.coreSmoothingPrincipal_smooth R) (C.coreSmoothingPrincipal_compact hR)
    (L R) (C.coreSmoothingLower_continuous R) (C.coreSmoothingLower_compact hR)
    (m R) (w R) hm hmc hw (C.coreWeightInput_compact hR)
  refine ⟨4*K,by positivity,fun r hr hrδ ω => ?_⟩
  let φ := GraphCutoff.scaledBump (V := V) r hr
  let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
  have hφ : φ.rOut ≤ δ := by change 2*r ≤ δ; linarith
  have hψ : ψ.rOut ≤ δ := by change 2*(2*r) ≤ δ; linarith
  let ξ := C.coreSmoothingTest hm hmc φ (u ω)
  let f := C.frmT ω.val
  let g := v ξ-C.coreSmoothing hm hmc φ (v ω)
  have hf := C.contDiff_frmT (fun k => (ω.property k).1)
  have hξ : C.frmT ξ.val = C.coreSmoothingRaw (m R) φ f :=
    (C.coreSmoothingTest_frmT hm hmc φ (u ω)).trans
      (C.smoothing_raw_congr φ (C.hilbertTestForm_coe ω))
  have hg : C.coreSmoothingRaw (m R) φ (v ω) =
      fun y => m R y • bumpConv φ (fun z => w R z • firstOrderRaw e (A R) (L R) f z) y := by
    rw [C.smoothing_raw_congr φ (C.coreDirac_test_coe ω)]
    unfold coreSmoothingRaw
    rw [C.coreDiracRaw_weighted_eq hR f]
  have hSupp : tsupport (C.frmT ξ.val) ⊆ Metric.closedBall (0:V) (2*R) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have hx' : 2*R < ‖x‖ := lt_of_not_ge fun h => hn (mem_closedBall_zero_iff.mpr h)
    apply hx
    rw [hξ,coreSmoothingRaw,C.coreSmoothingWeight_outside hR hx'.le,zero_smul]
  change ‖g‖ ≤ 4*K*‖u ω‖
  apply C.local_bumpConv_double_bound hδ hδ1 hDensity φ ψ hφ hψ (u ω) g K hK
  filter_upwards [C.coreDirac_test_coe ξ,C.coreSmoothing_coe hm hmc φ (v ω),
    Lp.coeFn_sub (v ξ) (C.coreSmoothing hm hmc φ (v ω))] with x hx₁ hx₂ hx₃
  change ‖g x‖ ≤ if ‖x‖ ≤ 2*R then K*(bumpConv φ (fun y => ‖(u ω) y‖) x+
    bumpConv ψ (fun y => ‖(u ω) y‖) x) else 0
  rw [show g x = (v ξ) x-(C.coreSmoothing hm hmc φ (v ω)) x from hx₃,
    hx₁,hx₂]
  by_cases hx : ‖x‖ ≤ 2*R
  · rw [ite_eq_left hx,← C.coreDiracRaw_eq hR hx,hξ,hg,
      C.convNorm_congr φ (C.hilbertTestForm_coe ω) x,C.convNorm_congr ψ (C.hilbertTestForm_coe ω) x]
    exact hKb r hr f hf x
  · rw [ite_eq_right hx]
    have ht : x ∉ tsupport (C.frmT ξ.val) := fun hz => hx (mem_closedBall_zero_iff.mp (hSupp hz))
    have hz : C.frmT ξ.val x = 0 := image_eq_zero_of_notMem_tsupport ht
    have hd := fderiv_of_notMem_tsupport ℝ ht
    unfold coreDiracRaw coreSmoothingRaw
    rw [hd,hz,C.coreSmoothingWeight_outside hR (le_of_lt (lt_of_not_ge hx)),zero_smul]
    simp

end Bost.Lafforgue.Chart

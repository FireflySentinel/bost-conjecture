module

public import Bost.Almost.DiracCliffordDefect
public import Bost.Almost.DiracCliffordConvolutionCommutator
public import Bost.Almost.DiracCliffordSymmetricRegularizer
public import Bost.Almost.DiracCliffordSymmetricConvolution
public import Bost.Almost.DiracCliffordLocalConvolutionBound
public import Bost.Almost.DualRegularizer

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal Convolution InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance cliffordTestCoreExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordTestCoreInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordTestCoreComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordTestCoreReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

theorem hilbertTestForm_dense : DenseRange (C.hilbertTestForm) := by
  let e := C.zeroWeightedEquiv
  have h := C.dense_test (s := 0) (p := 2) ENNReal.ofNat_ne_top
  have h' : Dense (e '' {f : C.wLp 0 2 | ∃ ω : TForm V, ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)}) :=
    e.surjective.denseRange.dense_image e.continuous h
  apply h'.mono
  rintro x ⟨f,⟨ω,hω,hf⟩,rfl⟩
  refine ⟨⟨ω,hω⟩,?_⟩
  change e (C.testFormWeighted ⟨ω,hω⟩) = e f
  congr 1
  apply Subtype.ext
  exact hf.symm

def coreSmoothingRaw (m : V → ℝ) (φ : ContDiffBump (0:V)) (f : V → H) (x : V) : H :=
  m x • bumpConv φ (fun y => (C.volumeDensity y * m y) • f y) x

theorem smoothingInput_local (m : V → ℝ) (hm : Continuous m) (f : L2) :
    LocallyIntegrable (fun y => (C.volumeDensity y*m y) • f y) volume := by
  have hf := ((Lp.memLp f).locallyIntegrable (show 1 ≤ (2:ℝ≥0∞) by norm_num)).mono_measure C.volume_le_vol
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hg := C.continuous_absDet.mul hm
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hi := hf.integrableOn_isCompact hK
  refine (hi.norm.const_mul |B|).mono' (hg.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' hK.isClosed.measurableSet]
  exact ae_of_all _ fun x hx => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_abs_self _)) (norm_nonneg _)

theorem coreSmoothingRaw_smooth {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (φ : ContDiffBump (0:V)) (f : L2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.coreSmoothingRaw m φ f) :=
  hm.smul (bumpConv_smooth φ (C.smoothingInput_local m hm.continuous f))

theorem coreSmoothingRaw_compact {m : V → ℝ} (hmc : HasCompactSupport m)
    (φ : ContDiffBump (0:V)) (f : L2) : HasCompactSupport (C.coreSmoothingRaw m φ f) :=
  hmc.mono fun x hx hz => hx (by unfold coreSmoothingRaw; rw [hz,zero_smul])

def coreSmoothingTest {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) (f : L2) : testFormSubmodule (V := V) :=
  ⟨C.unfrm (C.coreSmoothingRaw m φ f), C.dense_isTest_unfrm (C.coreSmoothingRaw_smooth hm φ f)
    (C.coreSmoothingRaw_compact hmc φ f)⟩

theorem coreSmoothingTest_frmT {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) (f : L2) :
    C.frmT (C.coreSmoothingTest hm hmc φ f).val = C.coreSmoothingRaw m φ f :=
  C.frmT_unfrm _

def coreSmoothing {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) (f : L2) : L2 :=
  C.hilbertTestForm (C.coreSmoothingTest hm hmc φ f)

theorem coreSmoothing_coe {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) (f : L2) :
    (C.coreSmoothing hm hmc φ f : V → H) =ᵐ[C.vol] C.coreSmoothingRaw m φ f := by
  exact (C.hilbertTestForm_coe (C.coreSmoothingTest hm hmc φ f)).trans
    (ae_of_all _ fun x => congrFun (C.coreSmoothingTest_frmT hm hmc φ f) x)


theorem smoothingInput_integrable {m : V → ℝ} (hm : Continuous m) (hmc : HasCompactSupport m)
    (f : L2) : Integrable (fun y => (C.volumeDensity y*m y) • f y) volume := by
  let g := fun y => (C.volumeDensity y*m y) • f y
  have hg : LocallyIntegrable g volume := C.smoothingInput_local m hm f
  have h0 : ∀ x ∉ tsupport m, g x = 0 := by
    intro x hx
    dsimp only [g]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_smul]
  have hi := (integrable_indicator_iff (isClosed_tsupport m).measurableSet).mpr (hg.integrableOn_isCompact hmc.isCompact)
  exact hi.congr (ae_of_all _ fun x => by
    by_cases hx : x ∈ tsupport m
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (h0 x hx).symm)

theorem smoothing_raw_congr {m : V → ℝ} (φ : ContDiffBump (0:V)) {f g : V → H}
    (h : f =ᵐ[C.vol] g) : C.coreSmoothingRaw m φ f = C.coreSmoothingRaw m φ g := by
  funext x
  unfold coreSmoothingRaw
  congr 1
  change (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => (C.volumeDensity y*m y) • f y)) x =
    (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => (C.volumeDensity y*m y) • g y)) x
  rw [convolution_lsmul_swap,convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono C.volume_le_vol)] with y hy
  rw [hy]


theorem coreSmoothing_symmetric {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hmc : HasCompactSupport m) (φ : ContDiffBump (0:V)) (f g : L2) :
    ⟪C.coreSmoothing hm hmc φ f,g⟫_ℂ = ⟪f,C.coreSmoothing hm hmc φ g⟫_ℂ := by
  let w := fun y : V => C.volumeDensity y*m y
  have hf := C.smoothingInput_integrable hm.continuous hmc f
  have hg := C.smoothingInput_integrable hm.continuous hmc g
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, ⟪C.coreSmoothingRaw m φ f x,g x⟫_ℂ ∂C.vol := by
      apply integral_congr_ae
      filter_upwards [C.coreSmoothing_coe hm hmc φ f] with x hx
      rw [hx]
    _ = ∫ x, ⟪bumpConv φ (fun y => w y • f y) x,w x • g x⟫_ℂ ∂volume := by
      rw [C.integral_volDensity]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change C.volumeDensity x • ⟪m x • bumpConv φ (fun y => w y • f y) x,g x⟫_ℂ =
          ⟪bumpConv φ (fun y => w y • f y) x,w x • g x⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (m x),inner_smul_left,RCLike.conj_ofReal,
          RCLike.real_smul_eq_coe_smul (K := ℂ) (w x) (g x),inner_smul_right,Complex.real_smul]
        simp only [w,RCLike.ofReal_mul]
        simp only [mul_assoc]
        rfl
    _ = ∫ x, ⟪w x • f x,bumpConv φ (fun y => w y • g y) x⟫_ℂ ∂volume := bumpConv_inner_swap φ hf hg
    _ = ∫ x, ⟪f x,C.coreSmoothingRaw m φ g x⟫_ℂ ∂C.vol := by
      rw [C.integral_volDensity]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ⟪w x • f x,bumpConv φ (fun y => w y • g y) x⟫_ℂ =
          C.volumeDensity x • ⟪f x,m x • bumpConv φ (fun y => w y • g y) x⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (w x) (f x),inner_smul_left,RCLike.conj_ofReal,
          RCLike.real_smul_eq_coe_smul (K := ℂ) (m x),inner_smul_right,Complex.real_smul]
        simp only [w,RCLike.ofReal_mul]
        simp only [mul_assoc]
        rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [C.coreSmoothing_coe hm hmc φ g] with x hx
      rw [hx]

end Bost.Lafforgue.Chart

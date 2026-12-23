module

public import Bost.Almost.DeRhamRawField
public import Bost.Almost.DeRhamRightJGraph
public import Bost.Almost.DeRhamThetaOneBound
public import Bost.Lafforgue.Poincare.WeilAlgCore

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (ρ : Z → ℝ × Ioi (0:ℝ)) (α : Z → ℝ) (hρ : Continuous ρ) (hα : Continuous α)
    (hz : ∀ z, C.region ((ρ z).1+α z) (ENNReal.ofReal (ρ z).2.val))

def rawTestSection (ω : TForm V) (hω : ω.IsTest) : C.WeightedRawSection ρ :=
  WeightedRawSection.const (C.frmT ω) (fun _ => ⟨univ,isOpen_univ,mem_univ _,fun w _ _ => C.pt_test_memLp ω hω (w.1/w.2) (ENNReal.ofReal w.2)⟩)

def rawJTestSection (ω : TForm V) (hω : ω.IsTest) : C.WeightedRawSection ρ where
  raw z := (C.JAraw (α z) (0,C.frmT ω)).2
  frozen z := ⟨C.thetaRawMomentRegion (α z),C.isOpen_thetaRawMomentRegion _,C.Jraw_test_moment_region _ _ (hz z),
    C.JAraw_test_memLp_open _ 0 ω hω⟩
  diff := C.JAraw_test_diff_tendsto ρ α hρ hα hz ω hω

theorem thetaOneRaw_open (a : ℝ) (b : ℝ × Ioi (0:ℝ)) (hb : C.region (b.1+a) (ENNReal.ofReal b.2.val)) :
    C.OpenWeightedMem (thetaRaw a (C.oneAmb : V → Lam V)) b := by
  refine ⟨C.thetaRawMomentRegion a,C.isOpen_thetaRawMomentRegion a,C.Jraw_test_moment_region a b hb,fun w hw _ => ?_⟩
  have h := C.thetaRaw_memLp_shift (a := a) (C.oneAmb_mem (C.thetaRawMomentRegion_region hw))
  rwa [add_sub_cancel_right] at h

def rawThetaOneSection : C.WeightedRawSection ρ where
  raw z := thetaRaw (α z) (C.oneAmb : V → Lam V)
  frozen z := C.thetaOneRaw_open _ _ (hz z)
  diff z₀ := by
    let f := thetaRaw (α z₀) (C.oneAmb : V → Lam V)
    have h := C.thetaOneRaw_open (α z₀) (ρ z₀) (hz z₀)
    obtain ⟨U,hU,hb,hmem⟩ := h
    have hf := C.th_aesm_thetaRaw (α z₀) C.oneAmb.aestronglyMeasurable
    have ht := C.tendsto_thetaRaw_sub_weightedNorm_open hf hU (ρ z₀) hb hmem
    have hc : Continuous (fun z => (α z-α z₀,ρ z)) :=
      (hα.sub (continuous_const : Continuous fun _ : Z => α z₀)).prodMk hρ
    have hstart : (α z₀-α z₀,ρ z₀) = (0,ρ z₀) := Prod.ext (sub_self _) rfl
    refine (ht.comp (hstart ▸ hc.tendsto z₀)).congr' (Eventually.of_forall fun z => ?_)
    change C.testWeightedNorm (thetaRaw (α z-α z₀) f-f) (ρ z) = _
    rw [thetaRaw_addParameter,sub_add_cancel]

include hρ hα hz in
theorem continuous_rawAugCoefficient (ω : TForm V) (hω : ω.IsTest) :
    Continuous (fun z => (C.JAraw (α z) (0,C.frmT ω)).1) := by
  let ρ' (z : Z) : ℝ × Ioi (0:ℝ) := ((ρ z).1+α z,(ρ z).2)
  have hρ' : Continuous ρ' := ((continuous_fst.comp hρ).add hα).prodMk (continuous_snd.comp hρ)
  let ν (z : Z) : ℝ × ℝ≥0∞ := ((ρ' z).1,ENNReal.ofReal (ρ' z).2.val)
  have hν : Continuous ν := (continuous_fst.comp hρ').prodMk
    (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd.comp hρ')))
  obtain ⟨M,hM⟩ := C.Jraw_bound (Set.range ν) (isCompact_range hν)
    (by rintro _ ⟨z,rfl⟩; exact hz z)
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let b := α z₀
  let v := thetaRaw (-b) (C.frmT ω)
  have hv : AEStronglyMeasurable v C.vol := C.th_aesm_thetaRaw _ (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have hvt := C.tendsto_thetaRaw_sub_weightedNorm_open hv (U := univ) isOpen_univ (ρ' z₀) (mem_univ _)
    (fun w _ _ => C.thetaRaw_memLp_test (-b) (w.1/w.2) (ENNReal.ofReal w.2) ω hω)
  have hcon : Continuous (fun z => (b-α z,ρ' z)) := (continuous_const.sub hα).prodMk hρ'
  have hstart : (b-α z₀,ρ' z₀) = (0,ρ' z₀) := Prod.ext (sub_self _) rfl
  have hlim : Tendsto (fun z => C.testWeightedNorm (thetaRaw (-α z) (C.frmT ω)-v) (ρ' z)) (𝓝 z₀) (𝓝 0) := by
    have ht := hvt.comp (hstart ▸ hcon.tendsto z₀)
    refine ht.congr' (Eventually.of_forall fun z => ?_)
    change C.testWeightedNorm (thetaRaw (b-α z) v-v) (ρ' z) = _
    rw [thetaRaw_addParameter,show b-α z+ -b = -α z by ring]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hbound := hlim.const_mul M
  rw [mul_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  exact Eventually.of_forall fun z => by
    let u := thetaRaw (-α z) (C.frmT ω)
    have hu := C.thetaRaw_memLp_test (-α z) (ρ' z).1 (ν z).2 ω hω
    have hv' := C.thetaRaw_memLp_test (-b) (ρ' z).1 (ν z).2 ω hω
    have huv := WeightedRawSection.weightedMem_sub (b := ρ' z) hu hv'
    have he := (C.Jraw_sub (hz z) hu hv').1
    have h := (hM (ν z) ⟨z,rfl⟩ 0 (u-v) huv).2.1
    change ‖(C.Jraw (0,u)).1-(C.Jraw (0,v)).1‖ ≤ _
    rw [← he]
    exact h

end Bost.Lafforgue.Chart

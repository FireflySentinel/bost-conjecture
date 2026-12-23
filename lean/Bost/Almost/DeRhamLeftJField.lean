module

public import Bost.Almost.DeRhamLeftJNorm
public import Bost.Almost.DeRhamRawField
public import Bost.Almost.DeRhamLeftJContinuity
public import Bost.Almost.DeRhamThetaOneBound

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)

def leftJWeight (z : Z) : ℝ × Ioi (0:ℝ) := (-t z,⟨q z,zero_lt_one.trans (hq1 z)⟩)

def leftJShiftedWeight (z : Z) : ℝ × Ioi (0:ℝ) := (-(t z+a z),⟨q z,zero_lt_one.trans (hq1 z)⟩)

omit [CompactSpace Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
include ht hq in
theorem continuous_leftJWeight : Continuous (leftJWeight t q hq1) := ht.neg.prodMk (hq.subtype_mk _)

omit [CompactSpace Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
include ht ha hq in
theorem continuous_leftJShiftedWeight : Continuous (leftJShiftedWeight t a q hq1) := (ht.add ha).neg.prodMk (hq.subtype_mk _)

include ht ha hp hz in
theorem uniform_JAtop_parameter_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z (y : ℂ × C.wLp (-(t z+a z)) ((Q₀) z)),
    ‖C.JAtop (t z+a z) 0 ((P) z) ((Q₀) z) y‖ ≤ M*‖y‖ := by
  let F (z : Z) : ℝ × ℝ × ℝ≥0∞ := (t z+a z,0,(P) z)
  have hF : Continuous F := (ht.add ha).prodMk (continuous_const.prodMk (ENNReal.continuous_ofReal.comp hp))
  let K := Set.range F
  have hK : IsCompact K := isCompact_range hF
  have hKr : ∀ w ∈ K, C.regionA w.1 w.2.1 w.2.2 := by
    rintro w ⟨z,rfl⟩
    exact ⟨add_nonneg (hz z).1 (hz z).2.1,le_rfl,by
      change C.region ((t z+a z)+0) (P z)
      rw [add_zero]
      exact (hz z).2.2⟩
  obtain ⟨M,hM⟩ := C.JAtop_bound K hK hKr
  refine ⟨|M|,abs_nonneg _,fun z y => ?_⟩
  exact (hM (F z) ⟨z,rfl⟩ ((Q₀) z) inferInstance inferInstance inferInstance y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

omit [MeasurableSpace V] [BorelSpace V] [CompactSpace Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] in
include ht hp hp1 hz in
private theorem eventually_regionA_fixed (z₀ : Z) :
    ∀ᶠ z in 𝓝 z₀, C.regionA (t z) (a z₀) ((P) z) := by
  let H (z : Z) := (t z+a z₀)*p z
  have hH : Continuous H := (ht.add continuous_const).mul hp
  have hpos : 0 < t z₀+a z₀ := (hz z₀).2.2.2.2.1
  have hcurv : ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv < H z₀ := by
    have e := (hz z₀).2.2.2.2.2
    rwa [ENNReal.toReal_ofReal (zero_lt_one.trans (hp1 z₀)).le] at e
  filter_upwards [(ht.add continuous_const).tendsto z₀ (Ioi_mem_nhds hpos),hH.tendsto z₀ (Ioi_mem_nhds hcurv)] with z hpos' hcurv'
  exact ⟨(hz z).1,(hz z₀).2.1,ENNReal.one_lt_ofReal.mpr (hp1 z),ENNReal.ofReal_ne_top,hpos',
    by rw [ENNReal.toReal_ofReal (zero_lt_one.trans (hp1 z)).le]; exact hcurv'⟩

local notation "σ" => leftJWeight t q hq1
local notation "σ'" => leftJShiftedWeight t a q hq1

include ht ha hp hq hp1 hz in
def deRhamLeftJRawSection (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2) : C.WeightedRawSection σ where
  raw z := ((C.JAtAmb (t z) (a z) ((P) z) ((Q₀) z) (C.ambOf' y)).2 : V → Lam V)
  frozen z := by
    refine ⟨C.leftJMomentRegion (a z),C.isOpen_leftJMomentRegion _,?_,
      C.JAtAmb_test_memLp_open (hz z) ENNReal.ofReal_ne_top y hy⟩
    have h := C.leftJMomentRegion_at (hz z) (ENNReal.one_lt_ofReal.mpr (hq1 z)) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (zero_lt_one.trans (hq1 z)).le] at h
    exact h
  diff z₀ := by
    obtain ⟨M,hM,hMb⟩ := C.uniform_JAtop_parameter_bound t a p q ht ha hp hz
    let Y := C.ambOf' y
    let X := C.hatThetaAmb (a z₀) Y
    let Fb := C.JAtAmb (t z₀) (a z₀) ((P) z₀) ((Q₀) z₀) Y
    have hX : ∀ w ∈ (univ : Set (ℝ × ℝ)), 0 < w.2 →
        MemLp (fun x => wt (w.1/w.2) x • (X.2 : V → Lam V) x) (ENNReal.ofReal w.2) C.vol := by
      intro w _ _
      have hm := C.thetaAmb_mem (a z₀) (C.hatTest (w.1/w.2+a z₀) (ENNReal.ofReal w.2) y hy).2.property
      rwa [add_sub_cancel_right] at hm
    have hXin := C.tendsto_thetaRaw_sub_weightedNorm_open X.2.aestronglyMeasurable isOpen_univ (σ' z₀) (mem_univ _) hX
    have hin : Tendsto (fun z => C.testWeightedNorm (thetaRaw (a z-a z₀) (X.2 : V → Lam V)-(X.2 : V → Lam V)) (σ' z)) (𝓝 z₀) (𝓝 0) := by
      have hc : Continuous (fun z => (a z-a z₀,σ' z)) := (ha.sub continuous_const).prodMk (continuous_leftJShiftedWeight t a q ht ha hq hq1)
      have hstart : (a z₀-a z₀,σ' z₀) = (0,σ' z₀) := Prod.ext (sub_self _) rfl
      have he := hXin.comp (hstart ▸ hc.tendsto z₀)
      exact he
    have hF := C.tendsto_leftJRawThetaDiff (hz z₀) (ENNReal.one_lt_ofReal.mpr (hq1 z₀)) ENNReal.ofReal_ne_top y hy
    have hF' : Tendsto (fun z : ℝ × (ℝ × Ioi (0:ℝ)) => C.testWeightedNorm (thetaRaw z.1 (Fb.2 : V → Lam V)-(Fb.2 : V → Lam V)) z.2) (𝓝 (0,σ z₀)) (𝓝 0) := by
      convert hF using 2
      refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
      exact (ENNReal.toReal_ofReal (zero_lt_one.trans (hq1 z₀)).le).symm
    have hout : Tendsto (fun z => C.testWeightedNorm (thetaRaw (a z₀-a z) (Fb.2 : V → Lam V)-(Fb.2 : V → Lam V)) (σ z)) (𝓝 z₀) (𝓝 0) := by
      have hc : Continuous (fun z => (a z₀-a z,σ z)) := (continuous_const.sub ha).prodMk (continuous_leftJWeight t q ht hq hq1)
      have hstart : (a z₀-a z₀,σ z₀) = (0,σ z₀) := Prod.ext (sub_self _) rfl
      have he := hF'.comp (hstart ▸ hc.tendsto z₀)
      exact he
    have hg : Continuous (fun z => Real.exp |a z| * M) := (Real.continuous_exp.comp ha.abs).mul continuous_const
    have hlim := (hg.tendsto z₀).mul hin
    have hlim' := hlim.add hout
    rw [mul_zero,add_zero] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [C.eventually_regionA_fixed t a p ht hp hp1 hz z₀] with z hb
    have hfix := C.JAtAmb_test_independent (q := Q₀ z) (v := Q₀ z₀) hb (hz z₀) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top y hy
    have hθ : C.hatThetaAmb (a z) Y-C.hatThetaAmb (a z₀) Y = C.hatThetaAmb (a z-a z₀) X-X := by
      change _ = C.hatThetaAmb (a z-a z₀) (C.hatThetaAmb (a z₀) Y)-_
      rw [C.hatThetaAmb_comp,sub_add_cancel]
    have he := C.JAtAmb_test_diff_bound (hz z) hb ENNReal.ofReal_ne_top y hy (hMb z)
    rw [hfix,hθ] at he
    have hin' := C.hatWeightedValue_theta_sub_eq (σ' z) (a z-a z₀) X
    have hout' := C.hatWeightedValue_theta_sub_eq (σ z) (a z₀-a z) Fb
    change C.hatWeightedValue (σ z).1 ((Q₀) z) _ ≤
      Real.exp |a z| * M * C.hatWeightedValue (σ' z).1 ((Q₀) z) _ + C.hatWeightedValue (σ z).1 ((Q₀) z) _ at he
    change C.hatWeightedValue (σ' z).1 (Q₀ z) (C.hatThetaAmb (a z-a z₀) X-X) = _ at hin'
    change C.hatWeightedValue (σ z).1 (Q₀ z) (C.hatThetaAmb (a z₀-a z) Fb-Fb) = _ at hout'
    change C.hatWeightedValue (σ z).1 (Q₀ z) (C.JAtAmb (t z) (a z) (P z) (Q₀ z) Y-Fb) ≤ Real.exp |a z| * M * C.hatWeightedValue (σ' z).1 (Q₀ z) (C.hatThetaAmb (a z-a z₀) X-X)+C.hatWeightedValue (σ z).1 (Q₀ z) (C.hatThetaAmb (a z₀-a z) Fb-Fb) at he
    rw [hin',hout'] at he
    exact (C.hatWeightedValue_form_sub_le (σ z) (C.JAtAmb (t z) (a z) ((P) z) ((Q₀) z) Y) Fb).trans he

end Bost.Lafforgue.Chart

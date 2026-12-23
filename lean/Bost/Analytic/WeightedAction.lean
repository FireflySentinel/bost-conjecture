module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter Topology

namespace Bost.Analytic

structure ContinuousLength (G : Type*) [TopologicalSpace G] [Group G] where
  toFun : G → ℝ
  continuous_toFun : Continuous toFun
  nonneg g : 0 ≤ toFun g
  one : toFun 1 = 0
  inv g : toFun g⁻¹ = toFun g
  mul_le g h : toFun (g * h) ≤ toFun g + toFun h

namespace ContinuousLength

variable {G H : Type*} [TopologicalSpace G] [Group G] [TopologicalSpace H] [Group H]

instance : CoeFun (ContinuousLength G) (fun _ => G → ℝ) := ⟨ContinuousLength.toFun⟩

def pullback (L : ContinuousLength H) (q : G →* H) (hq : Continuous q) : ContinuousLength G where
  toFun g := L (q g)
  continuous_toFun := L.continuous_toFun.comp hq
  nonneg g := L.nonneg (q g)
  one := by rw [map_one, L.one]
  inv g := by rw [map_inv, L.inv]
  mul_le g h := by rw [map_mul]; exact L.mul_le (q g) (q h)

def orbit {X : Type*} [PseudoMetricSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsIsometricSMul G X] (o : X) : ContinuousLength G where
  toFun g := dist o (g • o)
  continuous_toFun := continuous_const.dist
    (show Continuous (fun g : G => g • o) from
      continuous_smul.comp (continuous_id.prodMk continuous_const))
  nonneg _ := dist_nonneg
  one := by rw [one_smul, dist_self]
  inv g := by
    rw [← (isometry_smul X g).dist_eq, smul_inv_smul, dist_comm]
  mul_le g h := by
    rw [mul_smul]
    calc
      dist o (g • h • o) ≤ dist o (g • o) + dist (g • o) (g • h • o) := dist_triangle ..
      _ = _ := congrArg (dist o (g • o) + ·) ((isometry_smul X g).dist_eq o (h • o))

def scale (L : ContinuousLength G) (s : ℝ) (hs : 0 ≤ s) : ContinuousLength G where
  toFun g := s * L g
  continuous_toFun := continuous_const.mul L.continuous_toFun
  nonneg g := mul_nonneg hs (L.nonneg g)
  one := by rw [L.one, mul_zero]
  inv g := by rw [L.inv]
  mul_le g h := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (L.mul_le g h) hs

def zero : ContinuousLength G where
  toFun _ := 0
  continuous_toFun := continuous_const
  nonneg _ := le_rfl
  one := rfl
  inv _ := rfl
  mul_le _ _ := by simp

def add (L M : ContinuousLength G) : ContinuousLength G where
  toFun g := L g + M g
  continuous_toFun := L.continuous_toFun.add M.continuous_toFun
  nonneg g := add_nonneg (L.nonneg g) (M.nonneg g)
  one := by rw [L.one, M.one, add_zero]
  inv g := by rw [L.inv, M.inv]
  mul_le g h := (add_le_add (L.mul_le g h) (M.mul_le g h)).trans_eq (by abel)

noncomputable def weight (L : ContinuousLength G) (g : G) : ℝ := Real.exp (L g)

@[simp] theorem weight_zero (g : G) : (zero : ContinuousLength G).weight g = 1 := Real.exp_zero

theorem weight_add (L M : ContinuousLength G) (g : G) : (L.add M).weight g = L.weight g * M.weight g :=
  Real.exp_add _ _

theorem weight_mul_le (L : ContinuousLength G) (g h : G) :
    L.weight (g * h) ≤ L.weight g * L.weight h := by
  rw [weight, weight, weight, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (L.mul_le g h)

theorem weight_inv (L : ContinuousLength G) (g : G) : L.weight g⁻¹ = L.weight g := by
  rw [weight, weight, L.inv]

theorem scaled_tendstoUniformlyOn_zero (L : ContinuousLength G) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => fun g => L g / ((n : ℝ) + 1)) (fun _ => 0) atTop K := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image L.continuous_toFun.continuousOn
  have ht : Tendsto (fun n : ℕ => max M 0 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => max M 0) atTop (𝓝 (max M 0)) := tendsto_const_nhds
    have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using hc.mul hs
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn g hg
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hbound : L g ≤ max M 0 := (hM (mem_image_of_mem L hg)).trans (le_max_left _ _)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (div_nonneg (L.nonneg g) hden.le)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hbound hden.le) (by rwa [mul_one_div] at hn)

theorem scaled_weight_tendstoUniformlyOn_one (L : ContinuousLength G) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => fun g => Real.exp (L g / ((n : ℝ) + 1))) (fun _ => 1) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt : ContinuousAt Real.exp 0) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (L.scaled_tendstoUniformlyOn_zero hK) δ hδ] with n hn g hg
  have hh := hn g hg
  rw [dist_comm] at hh
  have h := hδ' hh
  rwa [Real.exp_zero, dist_comm] at h

end ContinuousLength

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {G H : Type*}
  [TopologicalSpace G] [Group G] [TopologicalSpace H] [Group H]

structure WeightedAction (L : ContinuousLength G) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  action : G →* (E ≃L[𝕜] E)
  continuous_orbit (v : E) : Continuous (fun g => action g v)
  growth (g : G) (v : E) : ‖action g v‖ ≤ L.weight g * ‖v‖

namespace WeightedAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def pullback {L : ContinuousLength H} (ρ : WeightedAction (𝕜 := 𝕜) L E)
    (q : G →* H) (hq : Continuous q) : WeightedAction (𝕜 := 𝕜) (L.pullback q hq) E where
  action := ρ.action.comp q
  continuous_orbit v := (ρ.continuous_orbit v).comp hq
  growth g v := ρ.growth (q g) v

def enlargeLength {L M : ContinuousLength G} (ρ : WeightedAction (𝕜 := 𝕜) L E)
    (h : ∀ g, L g ≤ M g) : WeightedAction (𝕜 := 𝕜) M E where
  action := ρ.action
  continuous_orbit := ρ.continuous_orbit
  growth g v := (ρ.growth g v).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h g)) (norm_nonneg v))

theorem inverse_growth {L : ContinuousLength G} (ρ : WeightedAction (𝕜 := 𝕜) L E) (g : G) (v : E) :
    ‖ρ.action g⁻¹ v‖ ≤ L.weight g * ‖v‖ := L.weight_inv g ▸ ρ.growth g⁻¹ v

theorem continuous_apply {L : ContinuousLength G} (ρ : WeightedAction (𝕜 := 𝕜) L E) :
    Continuous (fun p : G × E => ρ.action p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hw : ContinuousAt (fun q : G × E => L.weight q.1) p :=
    ((Real.continuous_exp.comp L.continuous_toFun).comp continuous_fst).continuousAt
  have hn : Tendsto (fun q : G × E => ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    have h : ContinuousAt (fun q : G × E => ‖q.2 - p.2‖) p :=
      (continuous_snd.sub continuous_const).norm.continuousAt
    simpa only [sub_self, norm_zero] using h.tendsto
  have hb : Tendsto (fun q : G × E => L.weight q.1 * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    simpa only [mul_zero] using hw.tendsto.mul hn
  have hzero : Tendsto (fun q : G × E => ρ.action q.1 (q.2 - p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun q => ρ.growth q.1 (q.2 - p.2)) hb)
  have ho := ((ρ.continuous_orbit p.2).comp continuous_fst).continuousAt (x := p)
  change Tendsto (fun q : G × E => ρ.action q.1 q.2) (𝓝 p) (𝓝 (ρ.action p.1 p.2))
  simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using hzero.add ho.tendsto

end WeightedAction
end Bost.Analytic

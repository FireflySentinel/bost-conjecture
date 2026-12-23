module

public import Bost.Lafforgue.Poincare.ActionPairing
public import Bost.Analytic.WeightedAction

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace
open Bost.Analytic

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

def orbitLength : ContinuousLength Q where
  toFun g := ‖g • (0 : V)‖
  continuous_toFun := (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  nonneg _ := norm_nonneg _
  one := by rw [one_smul, norm_zero]
  inv g := by
    calc ‖g⁻¹ • (0 : V)‖ = C.dist 0 (g⁻¹ • (0 : V)) := (C.dist_zero_left _).symm
      _ = C.dist (g • (0 : V)) (g • g⁻¹ • (0 : V)) := (C.dist_smul g _ _).symm
      _ = ‖g • (0 : V)‖ := by rw [smul_inv_smul, C.dist_comm, C.dist_zero_left]
  mul_le g h := by
    simp only [← C.dist_zero_left, mul_smul]
    exact (C.dist_triangle 0 (g • 0) (g • h • 0)).trans_eq
      (congrArg (C.dist 0 (g • 0) + ·) (C.dist_smul g 0 (h • 0)))

theorem chartAct_test_continuous {s : ℝ} {p : ℝ≥0∞} (ω : TForm V) (hω : ω.IsTest) (g₀ : Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 g₀, eLpNorm (fun A => wt s A •
      ((C.actAmb g (C.ambOf (C.frmT ω)) - C.actAmb g₀ (C.ambOf (C.frmT ω)) : C.Amb) :
        V → Lam V) A) p C.vol ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ :=
    (C.pt_isTest_hasCompactSupport ω hω).isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨K, hK⟩ : ∃ K : Set V, K = Metric.closedBall (0 : V) (‖g₀ • (0 : V)‖ + 1 + R) :=
    ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_closedBall _ _
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ≥0∞, c = C.vol K ^ (p.toReal⁻¹) := ⟨_, rfl⟩
  have hc : c ≠ ∞ := hc_def ▸
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hKc.measure_lt_top.ne
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε / (c.toReal + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hη_def]
    positivity
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ :=
    (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hU1 : ∀ᶠ g in 𝓝 g₀, ‖g • (0 : V)‖ < ‖g₀ • (0 : V)‖ + 1 :=
    (hcont.tendsto g₀).eventually_lt_const (lt_add_one _)
  have hact : Continuous fun z : Q × V => wt s z.2 • C.actRaw z.1 (C.frmT ω) z.2 :=
    ((pt_continuous_wt s).comp continuous_snd).smul
      (C.pt_continuous_actRaw (C.pt_isTest_continuous ω hω))
  filter_upwards [hU1, pt_unif_of_continuous hact g₀ hKc hη] with g hg1 hg2
  have hzero : ∀ h : Q, ‖h • (0 : V)‖ < ‖g₀ • (0 : V)‖ + 1 → ∀ A ∉ K,
      C.actRaw h (C.frmT ω) A = 0 := by
    intro h hh A hA
    refine C.pt_actRaw_eq_zero hR h A ?_
    rw [hK, Metric.mem_closedBall, dist_zero_right, not_le] at hA
    linarith
  have hum : AEStronglyMeasurable (C.frmT ω) C.vol :=
    (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)) C.vol :=
    (pt_continuous_wt s).aestronglyMeasurable.smul
      ((C.pt_aesm_actRaw g hum).sub (C.pt_aesm_actRaw g₀ hum))
  have hsupp : Function.support
      (fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)) ⊆ K := by
    intro A hA
    by_contra hAK
    apply hA
    simp only [hzero g hg1 A hAK, hzero g₀ (lt_add_one _) A hAK, sub_self, smul_zero]
  have hbound : ∀ A, ‖wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)‖ ≤ η := by
    intro A
    by_cases hA : A ∈ K
    · have h := hg2 A hA
      simpa only [smul_sub] using h.le
    · rw [hzero g hg1 A hA, hzero g₀ (lt_add_one _) A hA, sub_self, smul_zero, norm_zero]
      exact hη.le
  have hae : (fun A => wt s A •
      ((C.actAmb g (C.ambOf (C.frmT ω)) - C.actAmb g₀ (C.ambOf (C.frmT ω)) : C.Amb) :
        V → Lam V) A) =ᵐ[C.vol]
      fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A) := by
    filter_upwards [AEEqFun.coeFn_sub (C.actAmb g (C.ambOf (C.frmT ω)))
      (C.actAmb g₀ (C.ambOf (C.frmT ω))), C.pt_ae_actAmb_test ω hω g,
      C.pt_ae_actAmb_test ω hω g₀] with A h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2]
  rw [eLpNorm_congr_ae hae]
  refine (C.pt_eLpNorm_le_bound hmeas hsupp hbound).trans ?_
  rw [← hc_def, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [hη_def, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := c)]

theorem chartAct_norm (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) (f : C.wLp s p) :
    ‖C.actLin s p g f‖ ≤ Real.exp (|s| * ‖g • (0 : V)‖) * ‖f‖ := by
  have hu := (C.pt_mem_wLp_iff (f : C.Amb)).1 f.2
  have hle := C.pt_eLpNorm_actAmb_le (p := p) g (f : C.Amb) hu.aestronglyMeasurable
  rw [C.norm_wLp, C.norm_wLp]
  calc (eLpNorm (fun A => wt s A • (((C.actLin s p g f : C.wLp s p) : C.Amb) : V → Lam V) A)
        p C.vol).toReal
      ≤ (ENNReal.ofReal (Real.exp (|s| * ‖g • (0 : V)‖)) *
          eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

noncomputable def chartAct (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) :
    C.wLp s p →L[ℂ] C.wLp s p :=
  (C.actLin s p g).mkContinuous _ (C.chartAct_norm s p g)

theorem continuous_chartAct (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : C.wLp s p) : Continuous fun g : Q => C.chartAct s p g f := by
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ :=
    (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hop : ∀ (g : Q) (x : C.wLp s p), ((C.chartAct s p g x : C.wLp s p) : C.Amb) =
      C.actAmb g (x : C.Amb) := fun g x => rfl
  have hop2 : ∀ (g : Q) (x : C.wLp s p), C.chartAct s p g x = C.actLin s p g x := fun g x => rfl
  refine pt_continuous_of_dense (fun g x => C.chartAct s p g x) (fun g x y => map_sub _ x y) _
    (C.dense_test hp) ?_ ?_ f
  · rintro x ⟨ω, hω, hx⟩ g₀ ε hε
    filter_upwards [C.chartAct_test_continuous (p := p) ω hω g₀ (half_pos hε)] with g hg
    rw [C.norm_wLp, Submodule.coe_sub, hop, hop, hx]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg).trans_lt (half_lt_self hε)
  · intro g₀
    refine ⟨Real.exp (|s| * (‖g₀ • (0 : V)‖ + 1)), Real.exp_pos _, ?_⟩
    filter_upwards [(hcont.tendsto g₀).eventually_lt_const (lt_add_one _)] with g hg x
    have h1 : ‖C.chartAct s p g x‖ ≤ Real.exp (|s| * ‖g • (0 : V)‖) * ‖x‖ := by
      rw [hop2]
      exact C.chartAct_norm s p g x
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hg.le (abs_nonneg s))


def chartActEquiv (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) :
    C.wLp s p ≃L[ℂ] C.wLp s p :=
  ContinuousLinearEquiv.equivOfInverse (C.chartAct s p g) (C.chartAct s p g⁻¹)
    (fun x => Subtype.ext (by
      change C.actAmb g⁻¹ (C.actAmb g (x : C.Amb)) = (x : C.Amb)
      rw [C.pt_actAmb_mul, inv_mul_cancel, C.pt_actAmb_one]))
    (fun x => Subtype.ext (by
      change C.actAmb g (C.actAmb g⁻¹ (x : C.Amb)) = (x : C.Amb)
      rw [C.pt_actAmb_mul, mul_inv_cancel, C.pt_actAmb_one]))

def formWeightedAction (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    WeightedAction (𝕜 := ℂ) (C.orbitLength.scale |s| (abs_nonneg s)) (C.wLp s p) where
  action :=
    { toFun := C.chartActEquiv s p
      map_one' := ContinuousLinearEquiv.ext (funext fun x => Subtype.ext (C.pt_actAmb_one x.val))
      map_mul' := fun g h => ContinuousLinearEquiv.ext (funext fun x => Subtype.ext
        (C.pt_actAmb_mul g h x.val).symm) }
  continuous_orbit x := C.continuous_chartAct s p hp x
  growth g x := C.chartAct_norm s p g x


end Bost.Lafforgue.Chart

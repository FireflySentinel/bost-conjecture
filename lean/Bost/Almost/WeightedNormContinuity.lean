module

public import Bost.Almost.FieldNorm

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

def radialMomentIntegrand (f : V → Lam V) (a p : ℝ) (x : V) : ℝ :=
  Real.exp (-a * ‖x‖) * ‖f x‖ ^ p

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialMomentIntegrand_nonneg (f : V → Lam V) (a p : ℝ) (x : V) :
    0 ≤ radialMomentIntegrand f a p x :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)

theorem testMoment_eq_radial (f : V → Lam V) (b : ℝ × Ioi (0:ℝ)) :
    C.testMoment f b = ∫ x, radialMomentIntegrand f (b.1*b.2.val) b.2.val x ∂C.vol := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change ‖Real.exp (-(b.1*‖x‖)) • f x‖ ^ b.2.val =
    Real.exp (-(b.1*b.2.val)*‖x‖) * ‖f x‖ ^ b.2.val
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),
    ← Real.exp_mul]
  congr 2
  ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialMomentIntegrand_bound (f : V → Lam V) {a₀ a p₀ p p₁ : ℝ}
    (ha : a₀ ≤ a) (hp₀ : 0 ≤ p₀) (hp : p ∈ Icc p₀ p₁) (x : V) :
    ‖radialMomentIntegrand f a p x‖ ≤
      radialMomentIntegrand f a₀ p₀ x + radialMomentIntegrand f a₀ p₁ x := by
  rw [Real.norm_of_nonneg (radialMomentIntegrand_nonneg f a p x)]
  unfold radialMomentIntegrand
  rw [← mul_add]
  have ha' : -a * ‖x‖ ≤ -a₀ * ‖x‖ := mul_le_mul_of_nonneg_right (neg_le_neg ha) (norm_nonneg _)
  refine mul_le_mul (Real.exp_le_exp.mpr ha') ?_ (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  by_cases hn : ‖f x‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hn hp₀ hp.1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hn) hp.2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

theorem continuousOn_radialMoment {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    {a₀ p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (h₀ : Integrable (radialMomentIntegrand f a₀ p₀) C.vol)
    (h₁ : Integrable (radialMomentIntegrand f a₀ p₁) C.vol) :
    ContinuousOn (fun b : ℝ × ℝ => ∫ x, radialMomentIntegrand f b.1 b.2 x ∂C.vol)
      (Ici a₀ ×ˢ Icc p₀ p₁) := by
  intro b hb
  apply continuousWithinAt_of_dominated
    (bound := radialMomentIntegrand f a₀ p₀+radialMomentIntegrand f a₀ p₁)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have he : Continuous fun x : V => Real.exp (-z.1 * ‖x‖) :=
      Real.continuous_exp.comp ((continuous_const : Continuous fun _ : V => -z.1).mul continuous_norm)
    exact he.aestronglyMeasurable.mul
      (((Real.continuous_rpow_const (hp₀.le.trans hz.2.1)).measurable.comp_aemeasurable
        hf.norm.aemeasurable).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Eventually.of_forall (radialMomentIntegrand_bound f hz.1 hp₀.le hz.2)
  · exact h₀.add h₁
  · apply Eventually.of_forall
    intro x
    unfold radialMomentIntegrand
    have he : Continuous fun z : ℝ × ℝ => Real.exp (-z.1*‖x‖) := by fun_prop
    apply he.continuousWithinAt.mul
    by_cases hz : ‖f x‖ = 0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_mem ?_ hb
      intro z hz'
      rw [hz,Real.zero_rpow (hp₀.trans_le hz'.2.1).ne']
    · exact ((Real.continuous_const_rpow hz).comp continuous_snd).continuousWithinAt

theorem testWeightedNorm_eq_of_aestronglyMeasurable {f : V → Lam V}
    (hf : AEStronglyMeasurable f C.vol) (b : ℝ × Ioi (0 : ℝ)) :
    C.testWeightedNorm f b = C.testMoment f b ^ b.2.val⁻¹ := by
  unfold testWeightedNorm
  rw [MeasureTheory.toReal_eLpNorm]
  have h := lpNorm_eq_integral_norm_rpow_toReal (f := fun x => wt b.1 x • f x)
    (μ := C.vol) (p := ENNReal.ofReal b.2.val) (ENNReal.ofReal_ne_zero_iff.2 b.2.property)
    ENNReal.ofReal_ne_top ((pt_continuous_wt b.1).aestronglyMeasurable.smul hf)
  exact h.trans (by rw [ENNReal.toReal_ofReal b.2.property.le]; rfl)

theorem continuousOn_testWeightedNorm {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    {a₀ p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (h₀ : Integrable (radialMomentIntegrand f a₀ p₀) C.vol)
    (h₁ : Integrable (radialMomentIntegrand f a₀ p₁) C.vol) :
    ContinuousOn (C.testWeightedNorm f) {b : ℝ × Ioi (0 : ℝ) | a₀ ≤ b.1*b.2.val ∧ b.2.val ∈ Icc p₀ p₁} := by
  let k : ℝ × Ioi (0 : ℝ) → ℝ × ℝ := fun b => (b.1*b.2.val,b.2.val)
  have hk : Continuous k := (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hm : ContinuousOn (C.testMoment f) {b : ℝ × Ioi (0 : ℝ) | a₀ ≤ b.1*b.2.val ∧ b.2.val ∈ Icc p₀ p₁} :=
    ((C.continuousOn_radialMoment hf hp₀ h₀ h₁).comp hk.continuousOn (fun _ hb => hb)).congr
      (fun b _ => C.testMoment_eq_radial f b)
  refine (hm.rpow ((continuous_subtype_val.comp continuous_snd).inv₀
    (fun b => ne_of_gt b.2.property)).continuousOn (fun b _ => Or.inr (inv_pos.mpr b.2.property))).congr ?_
  exact fun b _ => C.testWeightedNorm_eq_of_aestronglyMeasurable hf b

end Bost.Lafforgue.Chart

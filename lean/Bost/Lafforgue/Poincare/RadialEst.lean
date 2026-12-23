module

public import Bost.Lafforgue.Poincare.RadialPoint
public import Bost.Lafforgue.Poincare.RadialEstFar

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem enorm_mul_lintegral_le_split [NormedSpace ℝ V] {E : Type*} [NormedAddCommGroup E]
    (y : V → E) (G : ℝ≥0∞) (hG : ∀ x : V, ‖x‖ ≤ 1 → ‖y x‖ₑ ≤ G) (A : V) :
    ‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • A)‖ₑ ≤
      G + ‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  have hρ : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖y (t • A)‖ₑ ≤ (Iic ‖A‖⁻¹).indicator (fun _ => G) t +
      {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A) := by
    intro t ht
    have hn : ‖t • A‖ = t * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    by_cases h : t ≤ ‖A‖⁻¹
    · rw [indicator_of_mem (show t ∈ Iic ‖A‖⁻¹ from h)]
      refine (hG _ ?_).trans le_self_add
      rw [hn]
      calc t * ‖A‖ ≤ ‖A‖⁻¹ * ‖A‖ := mul_le_mul_of_nonneg_right h hρ.le
        _ = 1 := inv_mul_cancel₀ hρ.ne'
    · push Not at h
      have h1 : 1 < ‖t • A‖ := by
        rw [hn]
        calc (1 : ℝ) = ‖A‖⁻¹ * ‖A‖ := (inv_mul_cancel₀ hρ.ne').symm
          _ < t * ‖A‖ := mul_lt_mul_of_pos_right h hρ
      rw [indicator_of_mem (show t • A ∈ {w : V | 1 < ‖w‖} from h1)]
      exact le_add_self
  have hAe : ‖A‖ₑ * ENNReal.ofReal ‖A‖⁻¹ = 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_inv_cancel₀ hρ.ne',
      ENNReal.ofReal_one]
  calc ‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • A)‖ₑ
      ≤ ‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ((Iic ‖A‖⁻¹).indicator (fun _ => G) t +
          {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A)) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hpt) _
    _ = ‖A‖ₑ * ((∫⁻ t in Ioc (0 : ℝ) 1, (Iic ‖A‖⁻¹).indicator (fun _ => G) t) +
          ∫⁻ t in Ioc (0 : ℝ) 1, {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic)]
    _ ≤ ‖A‖ₑ * (G * ENNReal.ofReal ‖A‖⁻¹ +
          ∫⁻ t in Ioc (0 : ℝ) 1, {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A)) := by
        gcongr
        rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
        gcongr
        calc volume (Iic ‖A‖⁻¹ ∩ Ioc 0 1) ≤ volume (Ioc 0 ‖A‖⁻¹) :=
              measure_mono fun t ht => ⟨ht.2.1, ht.1⟩
          _ = ENNReal.ofReal ‖A‖⁻¹ := by rw [Real.volume_Ioc, sub_zero]
    _ = _ := by rw [mul_add, ← mul_assoc, mul_comm ‖A‖ₑ G, mul_assoc, hAe, mul_one]

namespace Chart

variable (C : Chart V Q)

theorem wtIraw_le {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hcI : ∀ (y : V → Lam V) (x : V),
      ‖C.Iraw y x‖ₑ ≤ c * ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • x)‖ₑ)
    {s ε : ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ∞) (hε : 0 < ε)
    (hδ : 0 < s * p.toReal - ε * (p.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv)
    {A1 B1 : ℝ≥0∞} (hA1 : ∫⁻ A, ENNReal.ofReal (wt s A) ^ p.toReal ∂C.vol ≤ A1)
    (hB1 : ENNReal.ofReal ((1 / ε) ^ (p.toReal - 1) *
        ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) /
          (s * p.toReal - ε * (p.toReal - 1) -
            ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv))) ≤ B1)
    (y : V → Lam V) (G : ℝ≥0∞) (hy : Continuous y) (hG : ∀ x : V, ‖x‖ ≤ 1 → ‖y x‖ₑ ≤ G) :
    eLpNorm (fun A => wt s A • C.Iraw y A) p C.vol ≤
      c * (max 1 A1 * G + max 1 B1 * eLpNorm (fun A => wt s A • y A) p C.vol) := by
  have hP : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hP0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr0 : 0 ≤ 1 / p.toReal := by positivity
  have hr1 : 1 / p.toReal ≤ 1 := by rw [div_le_one hP0]; exact hP.le
  have hwt : ∀ A : V, 0 ≤ wt s A := fun A => (Real.exp_pos _).le
  have hwc : Continuous fun A : V => wt s A := by
    unfold wt
    fun_prop
  have hYf : Measurable ({w : V | 1 < ‖w‖}.indicator fun w => ‖y w‖ₑ) :=
    (continuous_enorm.comp hy).measurable.indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)
  have hYf1 : ∀ w : V, ‖w‖ ≤ 1 → {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) w = 0 :=
    fun w hw => indicator_of_notMem (show w ∉ {w : V | 1 < ‖w‖} from not_lt.2 hw) _
  have ha : Measurable fun A : V => ENNReal.ofReal (wt s A) :=
    ENNReal.measurable_ofReal.comp hwc.measurable
  have hI : Measurable fun A : V =>
      ∫⁻ t in Ioc (0 : ℝ) 1, {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A) :=
    (hYf.comp (measurable_snd.smul measurable_fst)).lintegral_prod_right'
  have hg2 : Measurable fun A : V => ENNReal.ofReal (wt s A) *
      (‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A)) :=
    ha.mul (continuous_enorm.measurable.mul hI)
  have hpt1 : ∀ A : V, ‖wt s A • C.Iraw y A‖ₑ ≤ c * (ENNReal.ofReal (wt s A) * G +
      ENNReal.ofReal (wt s A) * (‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
        {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A))) := by
    intro A
    rw [enorm_smul, Real.enorm_of_nonneg (hwt A)]
    calc ENNReal.ofReal (wt s A) * ‖C.Iraw y A‖ₑ
        ≤ ENNReal.ofReal (wt s A) * (c * (‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • A)‖ₑ)) := by
          rw [← mul_assoc c]
          exact mul_le_mul_right (hcI y A) _
      _ ≤ ENNReal.ofReal (wt s A) * (c * (G + ‖A‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
            {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • A))) :=
          mul_le_mul_right (mul_le_mul_right (enorm_mul_lintegral_le_split y G hG A) _) _
      _ = _ := by ring
  have hsum := ENNReal.lintegral_Lp_add_le (μ := C.vol) (ha.mul_const G).aemeasurable
    hg2.aemeasurable hP.le
  have hfar := C.far_bound hP hε hδ _ hYf hYf1
  have hE : ∫⁻ z, (ENNReal.ofReal (wt s z) *
      {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) z) ^ p.toReal ∂C.vol ≤
      ∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol := by
    refine lintegral_mono fun z => ?_
    rw [enorm_smul, Real.enorm_of_nonneg (hwt z)]
    gcongr
    exact indicator_le_self _ _ z
  have hcc : (c ^ p.toReal) ^ (1 / p.toReal) = c := by
    rw [one_div, ENNReal.rpow_rpow_inv hP0.ne']
  have hGG : (G ^ p.toReal) ^ (1 / p.toReal) = G := by
    rw [one_div, ENNReal.rpow_rpow_inv hP0.ne']
  have h1 : (∫⁻ x, (ENNReal.ofReal (wt s x) * G) ^ p.toReal ∂C.vol) ^ (1 / p.toReal) ≤
      max 1 A1 * G := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    rw [lintegral_mul_const _ (ha.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ hr0, hGG]
    exact mul_le_mul_left ((rpow_le_max_one hr0 hr1).trans (max_le_max le_rfl hA1)) _
  have h2 : (∫⁻ x, (ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
      {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • x))) ^ p.toReal ∂C.vol) ^
        (1 / p.toReal) ≤
      max 1 B1 * (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal) := by
    calc _ ≤ (B1 * ∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (hfar.trans (mul_le_mul' hB1 hE)) hr0
      _ = B1 ^ (1 / p.toReal) * (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0
      _ ≤ _ := mul_le_mul_left (rpow_le_max_one hr0 hr1) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun A => wt s A • C.Iraw y A) hp0 hpt
      (hwc.smul (C.continuous_Iraw hy)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun A => wt s A • y A) hp0 hpt
      (hwc.smul hy).aestronglyMeasurable]
  calc (∫⁻ x, ‖wt s x • C.Iraw y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (c * (ENNReal.ofReal (wt s x) * G +
          ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
            {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • x)))) ^ p.toReal ∂C.vol) ^
          (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt1 x) hP0.le) hr0
    _ = c * (∫⁻ x, (ENNReal.ofReal (wt s x) * G +
          ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
            {w : V | 1 < ‖w‖}.indicator (fun w => ‖y w‖ₑ) (t • x))) ^ p.toReal ∂C.vol) ^
          (1 / p.toReal) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg c _ hP0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP0.le hc),
          ENNReal.mul_rpow_of_nonneg _ _ hr0, hcc]
    _ ≤ c * (max 1 A1 * G + max 1 B1 *
          (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal)) :=
        mul_le_mul_right (hsum.trans (add_le_add h1 h2)) _

theorem Iraw_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K) (hKr : ∀ z ∈ K, C.region z.1 z.2) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ z ∈ K, ∀ (y : V → Lam V) (G : ℝ≥0∞), Continuous y →
      (∀ x : V, ‖x‖ ≤ 1 → ‖y x‖ₑ ≤ G) →
      eLpNorm (fun A => wt z.1 A • C.Iraw y A) z.2 C.vol ≤
        M * (G + eLpNorm (fun A => wt z.1 A • y A) z.2 C.vol) := by
  obtain ⟨c, hc, hcI⟩ := C.Iraw_enorm_le
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  have hb0 : 0 ≤ Real.sqrt C.curv := Real.sqrt_nonneg _
  have hgap : ∀ z ∈ K, 0 < z.1 * z.2.toReal -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := by
    intro z hz
    obtain ⟨hp1, hpt, hs, hκ⟩ := hKr z hz
    have hP : 0 < z.2.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hpt
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hn | hn
    · rw [hn]
      simp only [zero_tsub, Nat.cast_zero, zero_mul, sub_zero]
      positivity
    · rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
  have hT : MapsTo (fun z : ℝ × ℝ≥0∞ => z.2) K {a : ℝ≥0∞ | a ≠ ∞} :=
    fun z hz => (hKr z hz).2.1
  have hcontP : ContinuousOn (fun z : ℝ × ℝ≥0∞ => z.2.toReal) K :=
    ENNReal.continuousOn_toReal.comp continuous_snd.continuousOn hT
  have hcontg : ContinuousOn (fun z : ℝ × ℝ≥0∞ => z.1 * z.2.toReal -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv) K :=
    (continuous_fst.continuousOn.mul hcontP).sub continuousOn_const
  obtain ⟨z0, hz0K, hz0⟩ := hK.exists_isMinOn hKne hcontg
  obtain ⟨z1, -, hz1⟩ := hK.exists_isMaxOn hKne hcontP
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = z0.1 * z0.2.toReal -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ hgap z0 hz0K
  have hmin : ∀ z ∈ K, m ≤ z.1 * z.2.toReal -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv :=
    fun z hz => hmdef ▸ isMinOn_iff.1 hz0 z hz
  obtain ⟨P1, hP1def⟩ : ∃ P1 : ℝ, P1 = max z1.2.toReal 1 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P1 := hP1def ▸ le_max_right _ _
  have hPle : ∀ z ∈ K, z.2.toReal ≤ P1 :=
    fun z hz => hP1def ▸ (isMaxOn_iff.1 hz1 z hz).trans (le_max_left _ _)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = m / (2 * P1) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεP : ε * P1 = m / 2 := by
    rw [hεdef]
    field_simp
  have hc1n : 0 ≤ (1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) :=
    pow_nonneg (inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))) _
  obtain ⟨L1, hL1def⟩ : ∃ L1 : ℝ, L1 = max 1 (1 / ε) ^ P1 *
      ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) / (m / 2)) :=
    ⟨_, rfl⟩
  obtain ⟨s', hs'def⟩ : ∃ s' : ℝ,
      s' = (m + ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv) / 2 := ⟨_, rfl⟩
  have hreg : C.region s' 2 := by
    unfold Chart.region
    refine ⟨ENNReal.one_lt_two, by norm_num, by rw [hs'def]; positivity, ?_⟩
    have hn : (Module.finrank ℝ V : ℝ) ≤ ((Module.finrank ℝ V - 1 : ℕ) : ℝ) + 1 := by
      norm_cast
      omega
    have := mul_le_mul_of_nonneg_right
      (show (Module.finrank ℝ V : ℝ) - 1 ≤ ((Module.finrank ℝ V - 1 : ℕ) : ℝ) by linarith) hb0
    rw [ENNReal.toReal_ofNat, hs'def]
    linarith
  have hIm := C.lintegral_wt_lt_top hreg
  refine ⟨c * max (max 1 (∫⁻ A, ENNReal.ofReal (wt s' A ^ (2 : ℝ≥0∞).toReal) ∂C.vol))
    (max 1 (ENNReal.ofReal L1)), ENNReal.mul_ne_top hc (max_lt (max_lt ENNReal.one_lt_top hIm)
      (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top)).ne, ?_⟩
  intro z hz y G hy hG
  obtain ⟨hp1, hpt, hs, hκ⟩ := hKr z hz
  have hP : 1 < z.2.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hδm : m / 2 ≤ z.1 * z.2.toReal - ε * (z.2.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := by
    have h1 := hmin z hz
    have h2 : ε * (z.2.toReal - 1) ≤ m / 2 := by
      rw [← hεP]
      exact mul_le_mul_of_nonneg_left (by linarith [hPle z hz]) hε.le
    linarith
  have hδ : 0 < z.1 * z.2.toReal - ε * (z.2.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := by linarith
  have hA1 : ∫⁻ A, ENNReal.ofReal (wt z.1 A) ^ z.2.toReal ∂C.vol ≤
      ∫⁻ A, ENNReal.ofReal (wt s' A ^ (2 : ℝ≥0∞).toReal) ∂C.vol := by
    refine lintegral_mono fun A => ?_
    rw [ofReal_wt_rpow _ _ (by linarith) A, ENNReal.toReal_ofNat, wt, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_right (hmin z hz) (norm_nonneg A)
    rw [hs'def]
    nlinarith
  have hB1 : ENNReal.ofReal ((1 / ε) ^ (z.2.toReal - 1) *
      ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) /
        (z.1 * z.2.toReal - ε * (z.2.toReal - 1) -
          ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv))) ≤ ENNReal.ofReal L1 := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hL1def]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_left hc1n (by positivity) hδm)
      (div_nonneg hc1n hδ.le) (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    calc (1 / ε) ^ (z.2.toReal - 1) ≤ max 1 (1 / ε) ^ (z.2.toReal - 1) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
      _ ≤ max 1 (1 / ε) ^ P1 :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hPle z hz])
  have hmax : ∀ a b x u : ℝ≥0∞, c * (a * x + b * u) ≤ c * max a b * (x + u) := by
    intro a b x u
    calc c * (a * x + b * u) ≤ c * (max a b * x + max a b * u) :=
          mul_le_mul_right (add_le_add (mul_le_mul_left (le_max_left a b) x)
            (mul_le_mul_left (le_max_right a b) u)) c
      _ = c * max a b * (x + u) := by ring
  exact (C.wtIraw_le hc hcI hp1 hpt hε hδ hA1 hB1 y G hy hG).trans (hmax _ _ _ _)

end Chart

end Bost.Lafforgue

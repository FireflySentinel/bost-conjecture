module

public import Bost.Lafforgue.Poincare.RadialEstFar
public import Bost.Lafforgue.Poincare.Bounds

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def tailR (u : V) (R : ℝ) (y : V → Lam V) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (C.dist u x) *
    ∫⁻ t in {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * C.dist u x}, ‖y (C.geod u t x)‖ₑ

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfT_dist_smul {u : V} {g : Q} (hg : g • (0 : V) = u) (x : V) :
    C.dist u (g • x) = ‖x‖ := by
  rw [← hg, C.dist_smul, C.dist_zero_left]

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfT_geod_smul {u : V} {g : Q} (hg : g • (0 : V) = u) (t : ℝ) (x : V) :
    C.geod u t (g • x) = g • (t • x) := by
  rw [← hg, ← C.smul_geod, C.geod_zero_left]

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem eqfT_norm_le_smul {u : V} {g : Q} (hg : g • (0 : V) = u) (x : V) :
    ‖x‖ ≤ ‖g • x‖ + ‖u‖ := by
  have h1 := C.eqfT_dist_smul hg x
  have h2 : C.dist u 0 = ‖u‖ := by rw [C.dist_comm, C.dist_zero_left]
  have h3 : C.dist 0 (g • x) = ‖g • x‖ := C.dist_zero_left _
  have h := C.dist_triangle u 0 (g • x)
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem eqfT_norm_smul_le {u : V} {g : Q} (hg : g • (0 : V) = u) (x : V) :
    ‖g • x‖ ≤ ‖x‖ + ‖u‖ := by
  have h1 := C.eqfT_dist_smul hg x
  have h2 : C.dist 0 u = ‖u‖ := C.dist_zero_left _
  have h3 : C.dist 0 (g • x) = ‖g • x‖ := C.dist_zero_left _
  have h := C.dist_triangle 0 u (g • x)
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem eqfT_wt_le_smul {u : V} {g : Q} (hg : g • (0 : V) = u) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    wt s x ≤ Real.exp (s * ‖u‖) * wt s (g • x) := by
  rw [wt, wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (C.eqfT_norm_smul_le hg x) hs
  nlinarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem eqfT_wt_nonneg (s : ℝ) (A : V) : 0 ≤ wt s A := (Real.exp_pos _).le

theorem eqfT_ofReal_mul3 {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal d = ENNReal.ofReal (a * b * d) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb)]

theorem eqfT_measurable_tailR (u : V) (R : ℝ) {y : V → Lam V} (hy : Continuous y) :
    Measurable (C.tailR u R y) := by
  have hSm : MeasurableSet {q : V × ℝ | q.2 ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - q.2) * C.dist u q.1} :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (measurableSet_le measurable_const ((measurable_const.sub measurable_snd).mul
        ((C.continuous_dist_right u).measurable.comp measurable_fst)))
  have hFc : Continuous fun q : V × ℝ => ‖y (C.geod u q.2 q.1)‖ₑ :=
    continuous_enorm.comp (hy.comp (C.contDiff_geod.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))))
  have hF : Measurable ({q : V × ℝ | q.2 ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - q.2) * C.dist u q.1}.indicator
      fun q : V × ℝ => ‖y (C.geod u q.2 q.1)‖ₑ) :=
    hFc.measurable.indicator hSm
  have heq : C.tailR u R y = fun x => ENNReal.ofReal (C.dist u x) *
      ∫⁻ t, {q : V × ℝ | q.2 ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - q.2) * C.dist u q.1}.indicator
        (fun q : V × ℝ => ‖y (C.geod u q.2 q.1)‖ₑ) (x, t) := by
    funext x
    have hSx : MeasurableSet {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * C.dist u x} :=
      measurableSet_Ioc.inter (measurableSet_le measurable_const
      ((measurable_const.sub measurable_id).mul measurable_const))
    rw [tailR, ← lintegral_indicator hSx]
    rfl
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp (C.continuous_dist_right u).measurable).mul
    hF.lintegral_prod_right'

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfT_pointwise {u : V} {g : Q} (hg : g • (0 : V) = u) {s η R : ℝ} (hs : 0 ≤ s)
    (hη : 0 ≤ η) (y : V → Lam V) (x : V) :
    ENNReal.ofReal (wt s (g • x)) * C.tailR u R y (g • x) ≤
      ENNReal.ofReal (Real.exp (s * ‖u‖ - η * R)) *
        (ENNReal.ofReal (wt (s - η) x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(η * ‖t • x‖))) * ‖y (g • (t • x))‖ₑ)) := by
  have hSm : MeasurableSet {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * ‖x‖} :=
    measurableSet_Ioc.inter (measurableSet_le measurable_const
      ((measurable_const.sub measurable_id).mul measurable_const))
  have hnx := C.eqfT_norm_le_smul hg x
  rw [tailR, C.eqfT_dist_smul hg x]
  simp_rw [C.eqfT_geod_smul hg]
  calc ENNReal.ofReal (wt s (g • x)) * (ENNReal.ofReal ‖x‖ *
        ∫⁻ t in {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * ‖x‖}, ‖y (g • (t • x))‖ₑ)
      = ENNReal.ofReal ‖x‖ * ∫⁻ t in {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * ‖x‖},
          ENNReal.ofReal (wt s (g • x)) * ‖y (g • (t • x))‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal ‖x‖ * ∫⁻ t in {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1 - t) * ‖x‖},
          ENNReal.ofReal (Real.exp (s * ‖u‖ - η * R)) * ENNReal.ofReal (wt (s - η) x) *
            (ENNReal.ofReal (Real.exp (-(η * ‖t • x‖))) * ‖y (g • (t • x))‖ₑ) := by
        refine mul_le_mul_right (setLIntegral_mono' hSm fun t ht => ?_) _
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [eqfT_ofReal_mul3 (Real.exp_pos _).le (eqfT_wt_nonneg _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [wt, wt, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have ht0 : 0 ≤ t := ht.1.1.le
        have hn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        rw [hn]
        have h1 := mul_le_mul_of_nonneg_left hnx hs
        have h2 := mul_le_mul_of_nonneg_left ht.2 hη
        nlinarith
    _ ≤ ENNReal.ofReal ‖x‖ * ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (s * ‖u‖ - η * R)) * ENNReal.ofReal (wt (s - η) x) *
            (ENNReal.ofReal (Real.exp (-(η * ‖t • x‖))) * ‖y (g • (t • x))‖ₑ) :=
        mul_le_mul_right (lintegral_mono_set fun t ht => ht.1) _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), ofReal_norm]
        ring

theorem eqfT_tail_le {s ε : ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ∞) (hs : 0 ≤ s) (hε : 0 < ε)
    (hδ : 0 < (s - ε) * p.toReal - ε * (p.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv)
    {B1 : ℝ≥0∞} (hB1 : ENNReal.ofReal ((1 / ε) ^ (p.toReal - 1) *
        ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) /
          ((s - ε) * p.toReal - ε * (p.toReal - 1) -
            ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv))) ≤ B1)
    (R : ℝ) (u : V) (y : V → Lam V) (hy : Continuous y)
    (hy0 : ∀ w : V, ‖w‖ ≤ ‖u‖ + 1 → y w = 0) :
    eLpNorm (fun x => ENNReal.ofReal (wt s x) * C.tailR u R y x) p C.vol ≤
      ENNReal.ofReal (Real.exp (2 * (s * ‖u‖) - ε * R)) * max 1 B1 *
        eLpNorm (fun A => wt s A • y A) p C.vol := by
  obtain ⟨g, hg⟩ := C.exists_smul_eq u
  have hP : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hP0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr0 : 0 ≤ 1 / p.toReal := by positivity
  have hr1 : 1 / p.toReal ≤ 1 := by rw [div_le_one hP0]; exact hP.le
  have hwc : ∀ s : ℝ, Continuous fun A : V => wt s A := fun s => by
    unfold wt
    fun_prop
  have hgc : Continuous fun w : V => g • w := (C.contDiff_smul g).continuous
  have hYm : Measurable fun w : V => ENNReal.ofReal (Real.exp (-(ε * ‖w‖))) * ‖y (g • w)‖ₑ :=
    (ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun w : V => Real.exp (-(ε * ‖w‖))).measurable).mul
      (continuous_enorm.comp (hy.comp hgc)).measurable
  have hY1 : ∀ w : V, ‖w‖ ≤ 1 →
      ENNReal.ofReal (Real.exp (-(ε * ‖w‖))) * ‖y (g • w)‖ₑ = 0 := by
    intro w hw
    have h := C.eqfT_norm_smul_le hg w
    rw [hy0 _ (by linarith), ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, mul_zero]
  have hfar := C.far_bound hP hε hδ _ hYm hY1
  beta_reduce at hfar
  have h4 : ∀ z : V, ENNReal.ofReal (wt (s - ε) z) *
      (ENNReal.ofReal (Real.exp (-(ε * ‖z‖))) * ‖y (g • z)‖ₑ) =
        ENNReal.ofReal (wt s z) * ‖y (g • z)‖ₑ := by
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (eqfT_wt_nonneg _ _), wt, wt, ← Real.exp_add,
      show -((s - ε) * ‖z‖) + -(ε * ‖z‖) = -(s * ‖z‖) by ring]
  simp_rw [h4] at hfar
  have hFm : Measurable fun x => ENNReal.ofReal (wt s x) * C.tailR u R y x :=
    (ENNReal.measurable_ofReal.comp (hwc s).measurable).mul (C.eqfT_measurable_tailR u R hy)
  have h1 : ∫⁻ x, (ENNReal.ofReal (wt s x) * C.tailR u R y x) ^ p.toReal ∂C.vol =
      ∫⁻ x, (ENNReal.ofReal (wt s (g • x)) * C.tailR u R y (g • x)) ^ p.toReal ∂C.vol :=
    ((C.measurePreserving_smul g).lintegral_comp (hFm.pow_const _)).symm
  have h2 : ∫⁻ x, (ENNReal.ofReal (wt s (g • x)) * C.tailR u R y (g • x)) ^ p.toReal ∂C.vol ≤
      ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) ^ p.toReal *
        ∫⁻ x, (ENNReal.ofReal (wt (s - ε) x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(ε * ‖t • x‖))) * ‖y (g • (t • x))‖ₑ)) ^ p.toReal ∂C.vol := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    exact ENNReal.rpow_le_rpow (C.eqfT_pointwise hg hs hε.le y x) hP0.le
  have h5 : ∫⁻ z, (ENNReal.ofReal (wt s z) * ‖y (g • z)‖ₑ) ^ p.toReal ∂C.vol ≤
      ENNReal.ofReal (Real.exp (s * ‖u‖)) ^ p.toReal *
        ∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol := by
    have hG : Measurable fun v : V => ‖wt s v • y v‖ₑ ^ p.toReal :=
      (continuous_enorm.comp ((hwc s).smul hy)).measurable.pow_const _
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (s * ‖u‖)) ^ p.toReal *
          ‖wt s (g • z) • y (g • z)‖ₑ ^ p.toReal ∂C.vol := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
          refine ENNReal.rpow_le_rpow ?_ hP0.le
          rw [enorm_smul, Real.enorm_of_nonneg (eqfT_wt_nonneg _ _), ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (C.eqfT_wt_le_smul hg hs z)) _
      _ = _ := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top)]
          congr 1
          exact (C.measurePreserving_smul g).lintegral_comp hG
  have hall : ∫⁻ x, (ENNReal.ofReal (wt s x) * C.tailR u R y x) ^ p.toReal ∂C.vol ≤
      ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) ^ p.toReal *
        (B1 * (ENNReal.ofReal (Real.exp (s * ‖u‖)) ^ p.toReal *
          ∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol)) := by
    rw [h1]
    exact h2.trans (mul_le_mul_right (hfar.trans (mul_le_mul' hB1 h5)) _)
  have hrr : ∀ a : ℝ≥0∞, (a ^ p.toReal) ^ (1 / p.toReal) = a := fun a => by
    rw [one_div, ENNReal.rpow_rpow_inv hP0.ne']
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => ENNReal.ofReal (wt s x) *
      C.tailR u R y x) hp0 hpt hFm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun A => wt s A • y A) hp0 hpt
      ((hwc s).smul hy).aestronglyMeasurable]
  simp only [enorm_eq_self]
  calc (∫⁻ x, (ENNReal.ofReal (wt s x) * C.tailR u R y x) ^ p.toReal ∂C.vol) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) ^ p.toReal *
          (B1 * (ENNReal.ofReal (Real.exp (s * ‖u‖)) ^ p.toReal *
            ∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol))) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hall hr0
    _ = ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) * (B1 ^ (1 / p.toReal) *
          (ENNReal.ofReal (Real.exp (s * ‖u‖)) *
            (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0,
          ENNReal.mul_rpow_of_nonneg _ _ hr0, hrr, hrr]
    _ ≤ ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) * (max 1 B1 *
          (ENNReal.ofReal (Real.exp (s * ‖u‖)) *
            (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal))) := by
        gcongr
        exact rpow_le_max_one hr0 hr1
    _ = ENNReal.ofReal (Real.exp (s * ‖u‖ - ε * R)) * ENNReal.ofReal (Real.exp (s * ‖u‖)) *
          max 1 B1 * (∫⁻ x, ‖wt s x • y x‖ₑ ^ p.toReal ∂C.vol) ^ (1 / p.toReal) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          show s * ‖u‖ - ε * R + s * ‖u‖ = 2 * (s * ‖u‖) - ε * R by ring]

theorem tailR_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K) (hKr : ∀ z ∈ K, C.region z.1 z.2)
    (ρ₀ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ R : ℝ, 0 ≤ R → ∀ u : V, ‖u‖ ≤ ρ₀ → ∀ z ∈ K,
      ∀ y : V → Lam V, Continuous y → (∀ w : V, ‖w‖ ≤ ρ₀ + 1 → y w = 0) →
        eLpNorm (fun x => ENNReal.ofReal (wt z.1 x) * C.tailR u R y x) z.2 C.vol ≤
          M * ENNReal.ofReal (Real.exp (-(η * R))) * eLpNorm (fun A => wt z.1 A • y A) z.2 C.vol := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 0, ENNReal.zero_ne_top, by simp⟩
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
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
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
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = m / (4 * P1) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεP : ε * P1 = m / 4 := by
    rw [hεdef]
    field_simp
  have hc1n : 0 ≤ (1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) :=
    pow_nonneg (inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))) _
  obtain ⟨L1, hL1def⟩ : ∃ L1 : ℝ, L1 = max 1 (1 / ε) ^ P1 *
      ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) / (m / 2)) :=
    ⟨_, rfl⟩
  refine ⟨ε, hε, ENNReal.ofReal (Real.exp (2 * (S * ρ₀))) * max 1 (ENNReal.ofReal L1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne, ?_⟩
  intro R hR u hu z hz y hy hy0
  obtain ⟨hp1, hpt, hs, hκ⟩ := hKr z hz
  have hP : 1 < z.2.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hδm : m / 2 ≤ (z.1 - ε) * z.2.toReal - ε * (z.2.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := by
    have h1 := hmin z hz
    have h2 : ε * z.2.toReal ≤ m / 4 := by
      rw [← hεP]
      exact mul_le_mul_of_nonneg_left (hPle z hz) hε.le
    have h3 : ε * (z.2.toReal - 1) ≤ m / 4 := by
      rw [← hεP]
      exact mul_le_mul_of_nonneg_left (by linarith [hPle z hz]) hε.le
    nlinarith
  have hδ : 0 < (z.1 - ε) * z.2.toReal - ε * (z.2.toReal - 1) -
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv := by linarith
  have hB1 : ENNReal.ofReal ((1 / ε) ^ (z.2.toReal - 1) *
      ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) /
        ((z.1 - ε) * z.2.toReal - ε * (z.2.toReal - 1) -
          ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv))) ≤ ENNReal.ofReal L1 := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hL1def]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_left hc1n (by positivity) hδm)
      (div_nonneg hc1n hδ.le) (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    calc (1 / ε) ^ (z.2.toReal - 1) ≤ max 1 (1 / ε) ^ (z.2.toReal - 1) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
      _ ≤ max 1 (1 / ε) ^ P1 :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hPle z hz])
  have hzS : z.1 ≤ S := (le_abs_self z.1).trans (by simpa [Real.norm_eq_abs] using hS z hz)
  have hsu : z.1 * ‖u‖ ≤ S * ρ₀ := mul_le_mul hzS hu (norm_nonneg u) (hs.le.trans hzS)
  refine (C.eqfT_tail_le hp1 hpt hs.le hε hδ hB1 R u y hy
    fun w hw => hy0 w (by linarith)).trans (mul_le_mul_left ?_ _)
  calc ENNReal.ofReal (Real.exp (2 * (z.1 * ‖u‖) - ε * R)) * max 1 (ENNReal.ofReal L1)
      ≤ ENNReal.ofReal (Real.exp (2 * (S * ρ₀) + -(ε * R))) * max 1 (ENNReal.ofReal L1) := by
        gcongr
        linarith
    _ = _ := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

end Chart

end Bost.Lafforgue

module

public import Bost.Lafforgue.Poincare.Geom

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

def schBall (c : V) (R : ℝ) : Set V := {z | C.dist c z ≤ R}

noncomputable def schG (ω : TForm V) (k : ℕ) (u : V) (t : ℝ) (y : V) : Alt V k :=
  ((ω (k + 1) (C.geod u t y)).curryLeft (fderiv ℝ (fun s => C.geod u s y) t 1)).compContinuousLinearMap
    (fderiv ℝ (fun y => C.geod u t y) y)

theorem sch_radialAt_eq (u : V) (ω : TForm V) (k : ℕ) (y : V) :
    C.radialAt u ω k y = ∫ t in Ioc (0 : ℝ) 1, C.schG ω k u t y := by
  simp only [radialAt, schG]
  exact intervalIntegral.integral_of_le zero_le_one

theorem sch_dist_nonneg (x y : V) : 0 ≤ C.dist x y := by
  have h := C.dist_triangle x y x
  rw [C.dist_self, C.dist_comm y x] at h
  linarith

theorem sch_geod_eq (u : V) (t : ℝ) (x : V) :
    C.geod u t x = C.sec u • (t • ((C.sec u)⁻¹ • x)) := by
  have h := C.smul_geod (C.sec u) 0 t ((C.sec u)⁻¹ • x)
  rw [C.geod_zero_left, C.sec_smul_zero, smul_inv_smul] at h
  exact h.symm

theorem sch_geod_zero (u x : V) : C.geod u 0 x = u := by
  rw [sch_geod_eq, zero_smul, C.sec_smul_zero]

theorem sch_geod_one (u x : V) : C.geod u 1 x = x := by
  rw [sch_geod_eq, one_smul, smul_inv_smul]

theorem sch_norm_eq_dist (A : V) : ‖A‖ = C.dist 0 A := (C.dist_zero_left A).symm

theorem sch_abs_norm_sub_le (y z : V) : |‖y‖ - ‖z‖| ≤ C.dist y z := by
  rw [C.sch_norm_eq_dist, C.sch_norm_eq_dist]
  have h1 := C.dist_triangle 0 z y
  have h2 := C.dist_triangle 0 y z
  have h3 := C.dist_comm y z
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem sch_dist_geod_le (u x p : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.dist (C.geod u t x) p ≤ t * C.dist x p + (1 - t) * C.dist u p := by
  have h1 := C.dist_triangle (C.geod u t x) (C.geod u t p) p
  have h2 := C.dist_geod_geod_le u x p t ht
  have h3 := C.dist_geod u p t 1 ht ⟨zero_le_one, le_refl 1⟩
  rw [C.sch_geod_one, abs_of_nonpos (by linarith [ht.2])] at h3
  have h4 : -(t - 1) * C.dist u p = (1 - t) * C.dist u p := by ring
  linarith

theorem sch_dist_geod_le_of_le (u x p : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {R : ℝ}
    (hx : C.dist x p ≤ R) (hu : C.dist u p ≤ R) : C.dist (C.geod u t x) p ≤ R := by
  have h := C.sch_dist_geod_le u x p ht
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hx), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hu)]

theorem sch_continuous_geod : Continuous fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2 :=
  C.contDiff_geod.continuous

theorem sch_continuous_fderiv_geod_t :
    Continuous fun p : V × ℝ × V => fderiv ℝ (fun s => C.geod p.1 s p.2.2) p.2.1 := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : V × ℝ × V) (s : ℝ) => C.geod p.1 s p.2.2) :=
    C.contDiff_geod.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
  exact (h.fderiv (n := 0) contDiff_snd.fst (by simp)).continuous

theorem sch_continuous_fderiv_geod_x :
    Continuous fun p : V × ℝ × V => fderiv ℝ (fun y => C.geod p.1 p.2.1 y) p.2.2 := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : V × ℝ × V) (y : V) => C.geod p.1 p.2.1 y) :=
    C.contDiff_geod.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
  exact (h.fderiv (n := 0) contDiff_snd.snd (by simp)).continuous

theorem sch_continuous_frame_symm : Continuous fun A : V => ((C.frame A).symm : V →L[ℝ] V) :=
  C.contDiff_frame_symm.continuous

theorem sch_continuous_frame : Continuous fun A : V => (C.frame A : V →L[ℝ] V) :=
  C.contDiff_frame.continuous

theorem sch_isClosed_ball (c : V) (R : ℝ) : IsClosed (C.schBall c R) :=
  isClosed_le (C.continuous_dist_right c) continuous_const

theorem sch_isCompact_ball (c : V) (R : ℝ) : IsCompact (C.schBall c R) := by
  refine (isCompact_closedBall (0 : V) (‖c‖ + R)).of_isClosed_subset (C.sch_isClosed_ball c R)
    fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right, C.sch_norm_eq_dist, C.sch_norm_eq_dist]
  have := C.dist_triangle 0 c z
  have hz' : C.dist c z ≤ R := hz
  linarith

include C in
theorem sch_continuous_smul_left (g : Q) : Continuous fun A : V => g • A :=
  (C.contDiff_smul g).continuous

theorem sch_dist_sec (c w : V) : C.dist c (C.sec c • w) = ‖w‖ := by
  have h := C.dist_smul (C.sec c) 0 w
  rw [C.sec_smul_zero] at h
  rw [h, C.sch_norm_eq_dist]

theorem sch_preimage_ball (c : V) (R : ℝ) :
    (fun A : V => C.sec c • A) ⁻¹' C.schBall c R = Metric.closedBall 0 R := by
  ext w
  simp only [Set.mem_preimage, schBall, Set.mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right, C.sch_dist_sec]

theorem sch_norm_le_norm_comp (A : V →L[ℝ] ℝ) (O : V →L[ℝ] V) (hO : ∀ v, ‖O v‖ = ‖v‖) :
    ‖A‖ ≤ ‖A.comp O‖ := by
  have hinj : Function.Injective (O : V →ₗ[ℝ] V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have := hO v
    rw [show (O : V →ₗ[ℝ] V) v = O v from rfl] at hv
    rw [hv, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  obtain ⟨u, hu⟩ := hsurj v
  have hu' : O u = v := hu
  rw [← hu', hO u]
  exact (A.comp O).le_opNorm u

noncomputable def schO (g : Q) (w : V) : V →L[ℝ] V :=
  (C.frame (g • w) : V →L[ℝ] V).comp
    ((fderiv ℝ (fun B : V => g • B) w).comp ((C.frame w).symm : V →L[ℝ] V))

theorem sch_norm_O (g : Q) (w v : V) : ‖C.schO g w v‖ = ‖v‖ := by
  simpa [schO] using C.norm_frame_fderiv_smul g w v

theorem sch_schO_lip : ∃ c : ℝ, 0 ≤ c ∧ ∀ (g : Q) (w : V), ‖w‖ ≤ 1 →
    ‖C.schO g w - C.schO g 0‖ ≤ c * ‖w‖ := by
  obtain ⟨c, hc⟩ := C.frame_fderiv_smul_lip
  refine ⟨max c 0, le_max_right _ _, fun g w hw => ?_⟩
  have h0 : C.schO g 0 =
      (C.frame (g • (0 : V)) : V →L[ℝ] V).comp (fderiv ℝ (fun B : V => g • B) 0) := by
    ext v
    simp [schO, C.frame_zero]
  rw [h0]
  exact (hc g w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end Chart

variable [MeasurableSpace V] [BorelSpace V]

namespace Chart

variable (C : Chart V Q)

theorem sch_measurableSet_ball (c : V) (R : ℝ) : MeasurableSet (C.schBall c R) :=
  (C.sch_isClosed_ball c R).measurableSet

include C in
theorem sch_measurableEmbedding_smul (g : Q) : MeasurableEmbedding fun A : V => g • A :=
  (Homeomorph.mk (MulAction.toPerm g) (C.sch_continuous_smul_left g)
    (C.sch_continuous_smul_left g⁻¹)).measurableEmbedding

theorem sch_vol_ball (c : V) (R : ℝ) : C.vol (C.schBall c R) = C.vol (Metric.closedBall 0 R) := by
  rw [← (C.measurePreserving_smul (C.sec c)).measure_preimage
    (C.sch_measurableSet_ball c R).nullMeasurableSet, C.sch_preimage_ball]

theorem sch_vol_lt_top_of_isCompact {K : Set V} (hK : IsCompact K) : C.vol K < ∞ := by
  have := C.vol_isLocallyFinite
  exact hK.measure_lt_top

theorem sch_vol_ball_lt_top (c : V) (R : ℝ) : C.vol (C.schBall c R) < ∞ :=
  C.sch_vol_lt_top_of_isCompact (C.sch_isCompact_ball c R)

instance sch_sigmaFinite_vol : SigmaFinite C.vol := by
  have := C.vol_isLocallyFinite
  infer_instance

theorem sch_lintegral_smul_le (R : ℝ) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ h : V → ℝ≥0∞, Measurable h →
      ∫⁻ w in Metric.closedBall (0 : V) R, h (t • w) ∂C.vol ≤
        M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol := by
  obtain ⟨D, hD⟩ : ∃ D : V → ℝ,
      D = fun A => |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| := ⟨_, rfl⟩
  have hDc : Continuous D := by rw [hD]; exact C.continuous_absDet
  have hDpos : ∀ A, 0 < D A := fun A => by rw [hD]; exact C.dens_pos A
  have hvol : C.vol = volume.withDensity fun A => ENNReal.ofReal (D A) := by rw [hD]; rfl
  have hK : IsCompact (Metric.closedBall (0 : V) R ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hrc : Continuous fun q : V × ℝ => D q.1 / D (q.2 • q.1) :=
    (hDc.comp continuous_fst).div (hDc.comp (continuous_snd.smul continuous_fst))
      fun q => (hDpos _).ne'
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hrc.continuousOn
  refine ⟨ENNReal.ofReal M0, ENNReal.ofReal_ne_top, fun t ht0 ht1 h hh => ?_⟩
  have hρm : Measurable fun A => ENNReal.ofReal (D A) := hDc.measurable.ennreal_ofReal
  have hsm : Measurable fun w : V => t • w := (continuous_const_smul t).measurable
  have hs : MeasurableSet (Metric.closedBall (0 : V) R) := Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ w ∈ Metric.closedBall (0 : V) R,
      ENNReal.ofReal (D w) * h (t • w) ≤
        ENNReal.ofReal M0 * (ENNReal.ofReal (D (t • w)) * h (t • w)) := by
    intro w hw
    have hb : ‖D w / D (t • w)‖ ≤ M0 := hM0 (w, t) ⟨hw, ht0.le, ht1⟩
    have hM0nn : 0 ≤ M0 := (norm_nonneg _).trans hb
    have h1 : D w / D (t • w) ≤ M0 := (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hb)
    rw [div_le_iff₀ (hDpos _)] at h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM0nn]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl
  have hscale : ∀ F : V → ℝ≥0∞, Measurable F →
      ∫⁻ w, F (t • w) ∂volume = ENNReal.ofReal |(t ^ Module.finrank ℝ V)⁻¹| * ∫⁻ v, F v ∂volume := by
    intro F hF
    rw [← lintegral_map hF hsm, Measure.map_addHaar_smul volume ht0.ne', lintegral_smul_measure]
    rfl
  have e : ∫⁻ v, h v ∂C.vol = ∫⁻ v, ENNReal.ofReal (D v) * h v ∂volume := by
    rw [hvol]
    exact lintegral_withDensity_eq_lintegral_mul _ hρm hh
  calc ∫⁻ w in Metric.closedBall (0 : V) R, h (t • w) ∂C.vol
      = ∫⁻ w in Metric.closedBall (0 : V) R, ENNReal.ofReal (D w) * h (t • w) ∂volume := by
        rw [hvol]
        exact setLIntegral_withDensity_eq_setLIntegral_mul volume hρm (hh.comp hsm) hs
    _ ≤ ∫⁻ w in Metric.closedBall (0 : V) R,
          ENNReal.ofReal M0 * (ENNReal.ofReal (D (t • w)) * h (t • w)) ∂volume :=
        setLIntegral_mono' hs hpt
    _ ≤ ∫⁻ w, ENNReal.ofReal M0 * (ENNReal.ofReal (D (t • w)) * h (t • w)) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal M0 * ∫⁻ w, ENNReal.ofReal (D (t • w)) * h (t • w) ∂volume :=
        lintegral_const_mul _ ((hρm.comp hsm).mul (hh.comp hsm))
    _ = ENNReal.ofReal M0 * (ENNReal.ofReal |(t ^ Module.finrank ℝ V)⁻¹| *
          ∫⁻ v, ENNReal.ofReal (D v) * h v ∂volume) :=
        congrArg (ENNReal.ofReal M0 * ·) (hscale (fun v => ENNReal.ofReal (D v) * h v) (hρm.mul hh))
    _ = ENNReal.ofReal M0 * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol := by
        rw [e, abs_of_pos (inv_pos.2 (pow_pos ht0 _)), mul_assoc]

theorem sch_lintegral_geod_le (R : ℝ) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (c : V) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ h : V → ℝ≥0∞, Measurable h →
      ∫⁻ y in C.schBall c R, h (C.geod c t y) ∂C.vol ≤
        M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol := by
  obtain ⟨M, hM, hb⟩ := C.sch_lintegral_smul_le R
  refine ⟨M, hM, fun c t ht0 ht1 h hh => ?_⟩
  have hmp := C.measurePreserving_smul (C.sec c)
  have hemb := C.sch_measurableEmbedding_smul (C.sec c)
  have hgm : Measurable fun v : V => h (C.sec c • v) :=
    hh.comp (C.sch_continuous_smul_left (C.sec c)).measurable
  calc ∫⁻ y in C.schBall c R, h (C.geod c t y) ∂C.vol
      = ∫⁻ w in (fun A : V => C.sec c • A) ⁻¹' C.schBall c R,
          h (C.geod c t (C.sec c • w)) ∂C.vol :=
        (hmp.setLIntegral_comp_preimage_emb hemb (fun y => h (C.geod c t y)) _).symm
    _ = ∫⁻ w in Metric.closedBall (0 : V) R, h (C.sec c • (t • w)) ∂C.vol := by
        rw [C.sch_preimage_ball]
        congr 1
        funext w
        rw [C.sch_geod_eq, inv_smul_smul]
    _ ≤ M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h (C.sec c • v) ∂C.vol :=
        hb t ht0 ht1 (fun v => h (C.sec c • v)) hgm
    _ = M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol := by
        rw [hmp.lintegral_comp_emb hemb h]

theorem sch_vol_geod_preimage_null (y : V) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {N : Set V}
    (hN : C.vol N = 0) : C.vol {u | C.geod y s u ∈ N} = 0 := by
  set N' := toMeasurable C.vol N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : C.vol N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hcont : Continuous fun u => C.geod y s u :=
    C.sch_continuous_geod.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hT : MeasurableSet {u | C.geod y s u ∈ N'} := hcont.measurable hN'm
  refine measure_mono_null (t := ⋃ R : ℕ, {u | C.geod y s u ∈ N'} ∩ C.schBall y R) ?_
    (measure_iUnion_null fun R => ?_)
  · intro u hu
    obtain ⟨R, hR⟩ := exists_nat_ge (C.dist y u)
    exact mem_iUnion.2 ⟨R, subset_toMeasurable _ _ hu, hR⟩
  · obtain ⟨M, -, hb⟩ := C.sch_lintegral_geod_le R
    have h := hb y s hs0 hs1 (N'.indicator 1) (measurable_one.indicator hN'm)
    rw [lintegral_indicator_one hN'm, hN'0, mul_zero] at h
    have he : ∫⁻ u in C.schBall y R, N'.indicator 1 (C.geod y s u) ∂C.vol =
        C.vol ({u | C.geod y s u ∈ N'} ∩ C.schBall y R) := by
      rw [← Measure.restrict_apply hT, ← lintegral_indicator_one hT]
      rfl
    rw [he] at h
    exact nonpos_iff_eq_zero.1 h

theorem sch_continuous_tauW : Continuous fun q : V × V => C.tauW q.1 q.2 :=
  C.contDiff_tauW.continuous

theorem sch_contDiff_dtau : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : V × V => C.dtau q.1 q.2 := by
  have h := C.contDiff_tauW.comp (contDiff_fst.fst.prodMk contDiff_snd :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : (V × V) × V => (p.1.1, p.2))
  exact h.fderiv (f := fun (q : V × V) (y : V) => C.tauW q.1 y) contDiff_snd (by simp)

theorem sch_continuous_dtau : Continuous fun q : V × V => C.dtau q.1 q.2 :=
  C.sch_contDiff_dtau.continuous

theorem sch_tauW_le : ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ x y, C.tauW x y ≤ Ct :=
  ⟨1 / C.bumpMass, (one_div_pos.2 C.bumpMass_pos).le, fun _ _ =>
    div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) C.bumpMass_pos.le⟩

theorem sch_dist_le_of_tauW_ne (x y : V) (h : C.tauW x y ≠ 0) : C.dist x y ≤ Real.sqrt 2 := by
  by_contra hlt
  exact h (C.tauW_eq_zero x y (Real.lt_sq_of_sqrt_lt (not_le.1 hlt)).le)

theorem sch_dtau_eq_zero (x y : V) (h : Real.sqrt 2 < C.dist x y) : C.dtau x y = 0 := by
  have hev : C.tauW x =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {y' | Real.sqrt 2 < C.dist x y'} :=
      isOpen_lt continuous_const (C.continuous_dist_right x)
    filter_upwards [hopen.mem_nhds h] with y' hy'
    exact C.tauW_eq_zero x y' (Real.lt_sq_of_sqrt_lt hy').le
  simp only [dtau]
  rw [hev.fderiv_eq]
  simp

theorem sch_tauW_smul (g : Q) (x w : V) : C.tauW x (g • w) = C.tauW (g⁻¹ • x) w := by
  have h : C.dist x (g • w) = C.dist (g⁻¹ • x) w := by
    rw [← C.dist_smul g⁻¹ x (g • w), inv_smul_smul]
  simp only [tauW, bumpR, h]

theorem sch_dtau_smul (g : Q) (x w : V) :
    C.dtau (g⁻¹ • x) w = (C.dtau x (g • w)).comp (fderiv ℝ (fun B : V => g • B) w) := by
  have hfun : C.tauW (g⁻¹ • x) = C.tauW x ∘ fun B : V => g • B := by
    funext B
    exact (C.sch_tauW_smul g x B).symm
  simp only [dtau]
  rw [hfun, fderiv_comp w (C.differentiable_tauW x (g • w)) (C.differentiable_act g w)]

noncomputable def schBeta (q : V × V) : V →L[ℝ] ℝ :=
  (C.dtau q.1 q.2).comp ((C.frame q.2).symm : V →L[ℝ] V)

theorem sch_contDiff_beta : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C.schBeta :=
  C.sch_contDiff_dtau.clm_comp (C.contDiff_frame_symm.comp contDiff_snd)

theorem sch_beta_eq_zero (x w : V) (h : Real.sqrt 2 < C.dist x w) : C.schBeta (x, w) = 0 := by
  simp only [schBeta, C.sch_dtau_eq_zero x w h, ContinuousLinearMap.zero_comp]

theorem sch_beta_comp_O (g : Q) (x w : V) :
    (C.schBeta (x, g • w)).comp (C.schO g w) = C.schBeta (g⁻¹ • x, w) := by
  simp only [schBeta, schO, C.sch_dtau_smul g x w]
  ext v
  simp

theorem sch_beta_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : V × V, ‖C.schBeta q‖ ≤ B := by
  have hc : Continuous fun x' : V => C.schBeta (x', 0) :=
    C.sch_contDiff_beta.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) (Real.sqrt 2)).exists_bound_of_continuousOn
    hc.norm.continuousOn
  have h0 : ∀ x' : V, ‖C.schBeta (x', 0)‖ ≤ max B 0 := by
    intro x'
    by_cases hx : x' ∈ Metric.closedBall (0 : V) (Real.sqrt 2)
    · have := hB x' hx
      rw [norm_norm] at this
      exact this.trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [C.sch_beta_eq_zero x' 0 (by rwa [C.dist_comm, ← C.sch_norm_eq_dist]), norm_zero]
      exact le_max_right _ _
  refine ⟨max B 0, le_max_right _ _, fun q => ?_⟩
  obtain ⟨x, y⟩ := q
  have e := C.sch_beta_comp_O (C.sec y) x 0
  rw [C.sec_smul_zero] at e
  calc ‖C.schBeta (x, y)‖ ≤ ‖(C.schBeta (x, y)).comp (C.schO (C.sec y) 0)‖ :=
        sch_norm_le_norm_comp _ _ (C.sch_norm_O _ 0)
    _ = ‖C.schBeta ((C.sec y)⁻¹ • x, 0)‖ := by rw [e]
    _ ≤ max B 0 := h0 _

theorem sch_dtau_frame_le : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ x y,
    ‖(C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V)‖ ≤ Cb := by
  obtain ⟨B, hB0, hB⟩ := C.sch_beta_le
  exact ⟨B, hB0, fun x y => hB (x, y)⟩

theorem sch_tauW_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y y', |C.tauW x y - C.tauW x y'| ≤ L * C.dist y y' := by
  set φ : ℝ → ℝ := fun r => Real.smoothTransition (2 - r ^ 2) with hφ
  have hφc : ContDiff ℝ 1 φ :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub (contDiff_id.pow 2))
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr => ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hr
    refine Real.smoothTransition.zero_of_nonpos ?_
    rcases hr with hr | hr <;> nlinarith
  obtain ⟨K, hK⟩ := hφc.lipschitzWith_of_hasCompactSupport hφs (by simp)
  have hm := C.bumpMass_pos
  refine ⟨K / C.bumpMass, div_nonneg K.coe_nonneg hm.le, fun x y y' => ?_⟩
  have h1 : |φ (C.dist x y) - φ (C.dist x y')| ≤ K * |C.dist x y - C.dist x y'| := by
    have := hK.dist_le_mul (C.dist x y) (C.dist x y')
    simpa [Real.dist_eq] using this
  have h2 : |C.dist x y - C.dist x y'| ≤ C.dist y y' := by
    have a1 := C.dist_triangle x y y'
    have a2 := C.dist_triangle x y' y
    have a3 := C.dist_comm y y'
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have h3 : C.tauW x y - C.tauW x y' = (φ (C.dist x y) - φ (C.dist x y')) / C.bumpMass := by
    simp only [tauW, bumpR, hφ]
    ring
  rw [h3, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc |φ (C.dist x y) - φ (C.dist x y')| ≤ K * |C.dist x y - C.dist x y'| := h1
    _ ≤ K * C.dist y y' := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    _ = K / C.bumpMass * C.dist y y' * C.bumpMass := by field_simp

theorem sch_beta_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x' w : V, ‖w‖ ≤ 1 →
    ‖C.schBeta (x', 0) - C.schBeta (x', w)‖ ≤ L * ‖w‖ := by
  have hP : Continuous fun q : V × V => ‖fderiv ℝ (fun w => C.schBeta (q.1, w)) q.2‖ := by
    have h := C.sch_contDiff_beta.comp (contDiff_fst.fst.prodMk contDiff_snd :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : (V × V) × V => (p.1.1, p.2))
    exact (h.fderiv (f := fun (q : V × V) (w : V) => C.schBeta (q.1, w)) (n := 0) contDiff_snd
      (by simp)).continuous.norm
  obtain ⟨L1, hL1⟩ := ((isCompact_closedBall (0 : V) (Real.sqrt 2 + 1)).prod
    (isCompact_closedBall (0 : V) 1)).exists_bound_of_continuousOn hP.continuousOn
  refine ⟨max L1 0, le_max_right _ _, fun x' w hw => ?_⟩
  by_cases hx : ‖x'‖ ≤ Real.sqrt 2 + 1
  · have hd : ∀ z ∈ Metric.closedBall (0 : V) 1,
        DifferentiableAt ℝ (fun w => C.schBeta (x', w)) z :=
      fun z _ => ((C.sch_contDiff_beta.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) z
    have hbd : ∀ z ∈ Metric.closedBall (0 : V) 1,
        ‖fderiv ℝ (fun w => C.schBeta (x', w)) z‖ ≤ max L1 0 := by
      intro z hz
      exact ((Real.le_norm_self _).trans (hL1 (x', z) ⟨by simpa using hx, hz⟩)).trans
        (le_max_left _ _)
    have := (convex_closedBall (0 : V) 1).norm_image_sub_le_of_norm_fderiv_le hd hbd
      (by simpa using hw) (Metric.mem_closedBall_self zero_le_one)
    simpa using this
  · rw [not_le] at hx
    have hfar : ∀ z : V, ‖z‖ ≤ 1 → Real.sqrt 2 < C.dist x' z := by
      intro z hz
      have := C.dist_triangle 0 z x'
      rw [← C.sch_norm_eq_dist, C.dist_comm z x', ← C.sch_norm_eq_dist] at this
      linarith
    rw [C.sch_beta_eq_zero x' 0 (hfar 0 (by simp)), C.sch_beta_eq_zero x' w (hfar w hw),
      sub_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

theorem sch_dtau_frame_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y y', C.dist y y' ≤ 1 →
    ‖(C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V) -
        (C.dtau x y').comp ((C.frame y').symm : V →L[ℝ] V)‖ ≤ L * C.dist y y' := by
  obtain ⟨L1, hL10, hL1⟩ := C.sch_beta_lip
  obtain ⟨B, hB0, hB⟩ := C.sch_beta_le
  obtain ⟨c, hc0, hc⟩ := C.sch_schO_lip
  refine ⟨L1 + B * c, add_nonneg hL10 (mul_nonneg hB0 hc0), fun x y y' hyy => ?_⟩
  have hw : ‖(C.sec y)⁻¹ • y'‖ = C.dist y y' := (C.dist_eq_norm_inv_smul y y').symm
  have hw1 : ‖(C.sec y)⁻¹ • y'‖ ≤ 1 := by rw [hw]; exact hyy
  have e0 := C.sch_beta_comp_O (C.sec y) x 0
  have ew := C.sch_beta_comp_O (C.sec y) x ((C.sec y)⁻¹ • y')
  rw [C.sec_smul_zero] at e0
  rw [smul_inv_smul] at ew
  have hsplit : (C.schBeta (x, y) - C.schBeta (x, y')).comp (C.schO (C.sec y) 0) =
      (C.schBeta ((C.sec y)⁻¹ • x, 0) - C.schBeta ((C.sec y)⁻¹ • x, (C.sec y)⁻¹ • y')) +
        (C.schBeta (x, y')).comp
          (C.schO (C.sec y) ((C.sec y)⁻¹ • y') - C.schO (C.sec y) 0) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, e0, ew]
    abel
  show ‖C.schBeta (x, y) - C.schBeta (x, y')‖ ≤ (L1 + B * c) * C.dist y y'
  calc ‖C.schBeta (x, y) - C.schBeta (x, y')‖
      ≤ ‖(C.schBeta (x, y) - C.schBeta (x, y')).comp (C.schO (C.sec y) 0)‖ :=
        sch_norm_le_norm_comp _ _ (C.sch_norm_O _ 0)
    _ ≤ ‖C.schBeta ((C.sec y)⁻¹ • x, 0) - C.schBeta ((C.sec y)⁻¹ • x, (C.sec y)⁻¹ • y')‖ +
          ‖C.schBeta (x, y')‖ *
            ‖C.schO (C.sec y) ((C.sec y)⁻¹ • y') - C.schO (C.sec y) 0‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ L1 * ‖(C.sec y)⁻¹ • y'‖ + B * (c * ‖(C.sec y)⁻¹ • y'‖) :=
        add_le_add (hL1 _ _ hw1) (mul_le_mul (hB _) (hc _ _ hw1) (norm_nonneg _) hB0)
    _ = (L1 + B * c) * C.dist y y' := by rw [hw]; ring

end Chart

end Bost.Lafforgue

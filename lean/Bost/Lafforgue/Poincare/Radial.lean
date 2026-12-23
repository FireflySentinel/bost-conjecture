module

public import Bost.Lafforgue.Poincare.Weil
public import Bost.Lafforgue.Poincare.Bounds
public import Bost.Lafforgue.Poincare.RadialEst

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem Jraw_eq (c : ℂ) (f : V → Lam V) :
    C.Jraw (c, f) = (C.E0raw f, C.Kraw f + C.Iraw (C.Eraw f)) := by
  simp only [Jraw, Jaug, E0raw, Kraw, Iraw, Eraw, C.unfrm_frmT, C.frmT_add]

omit [MeasurableSpace V] [BorelSpace V] in
theorem exp_smul_wt_smul (s : ℝ) (A : V) (v : Lam V) : Real.exp (s * ‖A‖) • (wt s A • v) = v := by
  rw [smul_smul, mul_comm (Real.exp _), wt_mul_exp, one_smul]

theorem aesm_of_memLp_wt {s : ℝ} {p : ℝ≥0∞} {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) : AEStronglyMeasurable f C.vol := by
  have h : AEStronglyMeasurable (fun A => Real.exp (s * ‖A‖) • (wt s A • f A)) C.vol :=
    (Continuous.aestronglyMeasurable (f := fun A : V => Real.exp (s * ‖A‖)) (by fun_prop)).smul
      hf.aestronglyMeasurable
  exact h.congr (Eventually.of_forall fun A => exp_smul_wt_smul s A (f A))

theorem vol_normBall_ne_top (R : ℝ) : C.vol {z : V | ‖z‖ ≤ R} ≠ ∞ := by
  have := C.vol_isLocallyFinite
  have h : {z : V | ‖z‖ ≤ R} = Metric.closedBall 0 R := by
    ext z
    simp
  rw [h]
  exact (isCompact_closedBall 0 R).measure_lt_top.ne

theorem lintegral_enorm_le_of_memLp_wt {s S : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hs : |s| ≤ S) {f : V → Lam V} (hf : MemLp (fun A => wt s A • f A) p C.vol) {R : ℝ}
    {B : Set V} (hB : B ⊆ {z | ‖z‖ ≤ R}) :
    ∫⁻ z in B, ‖f z‖ₑ ∂C.vol ≤ ENNReal.ofReal (Real.exp (S * R)) *
      (max 1 (C.vol {z | ‖z‖ ≤ R}) * eLpNorm (fun A => wt s A • f A) p C.vol) := by
  set g : V → Lam V := fun A => wt s A • f A with hg
  set BR : Set V := {z | ‖z‖ ≤ R} with hBR
  have hBRm : MeasurableSet BR := (isClosed_le continuous_norm continuous_const).measurableSet
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq : 0 ≤ 1 / p.toReal := by positivity
  have hq1 : 1 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr hpr
  have hga : AEStronglyMeasurable g (C.vol.restrict BR) := hf.aestronglyMeasurable.restrict
  calc ∫⁻ z in B, ‖f z‖ₑ ∂C.vol ≤ ∫⁻ z in BR, ‖f z‖ₑ ∂C.vol := lintegral_mono_set hB
    _ ≤ ∫⁻ z in BR, ENNReal.ofReal (Real.exp (S * R)) * ‖g z‖ₑ ∂C.vol := by
        refine setLIntegral_mono' hBRm fun z hz => ?_
        have hz' : ‖z‖ ≤ R := hz
        have hle : s * ‖z‖ ≤ S * R :=
          calc s * ‖z‖ ≤ |s| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg z)
            _ ≤ S * R := mul_le_mul hs hz' (norm_nonneg z) ((abs_nonneg s).trans hs)
        rw [← exp_smul_wt_smul s z (f z), enorm_smul, Real.enorm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hle)) _
    _ = ENNReal.ofReal (Real.exp (S * R)) * eLpNorm g 1 (C.vol.restrict BR) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm hga]
    _ ≤ ENNReal.ofReal (Real.exp (S * R)) * (max 1 (C.vol BR) * eLpNorm g p C.vol) := by
        refine mul_le_mul_right ?_ _
        refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hga).trans ?_
        rw [mul_comm, Measure.restrict_apply_univ]
        refine mul_le_mul' (rpow_le_max_one ?_ ?_) (eLpNorm_mono_measure _ Measure.restrict_le_self)
        · simp only [ENNReal.toReal_one, one_div_one]
          linarith
        · simp only [ENNReal.toReal_one, one_div_one]
          linarith

theorem ofReal_integral_norm_le_of_memLp_wt {s S : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hs : |s| ≤ S) {f : V → Lam V} (hf : MemLp (fun A => wt s A • f A) p C.vol) {R : ℝ}
    {B : Set V} (hB : B ⊆ {z | ‖z‖ ≤ R}) :
    ENNReal.ofReal (∫ z in B, ‖f z‖ ∂C.vol) ≤ ENNReal.ofReal (Real.exp (S * R)) *
      (max 1 (C.vol {z | ‖z‖ ≤ R}) * eLpNorm (fun A => wt s A • f A) p C.vol) := by
  rw [integral_norm_eq_lintegral_enorm (C.aesm_of_memLp_wt hf).restrict]
  exact ENNReal.ofReal_toReal_le.trans (C.lintegral_enorm_le_of_memLp_wt hp hpt hs hf hB)

theorem locallyIntegrable_of_memLp_wt {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {f : V → Lam V} (hf : MemLp (fun A => wt s A • f A) p C.vol) : LocallyIntegrable f C.vol := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    (C.aesm_of_memLp_wt hf).restrict, ?_⟩
  show ∫⁻ z in Metric.ball x 1, ‖f z‖ₑ ∂C.vol < ∞
  refine (C.lintegral_enorm_le_of_memLp_wt hp hpt le_rfl hf (R := ‖x‖ + 1) fun z hz => ?_).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top (C.vol_normBall_ne_top _).lt_top) hf))
  have h1 : ‖z - x‖ < 1 := mem_ball_iff_norm.1 hz
  have h2 := norm_sub_norm_le z x
  show ‖z‖ ≤ ‖x‖ + 1
  linarith

theorem continuous_Eraw {f : V → Lam V} (hf : LocallyIntegrable f C.vol) :
    Continuous (C.Eraw f) := by
  obtain ⟨c, r, h⟩ := C.Eraw_lipschitz
  rw [continuous_iff_continuousAt]
  intro y
  have hd : Tendsto (fun y' => C.dist y y') (𝓝 y) (𝓝 0) := by
    have := (C.continuous_dist_right y).tendsto y
    rwa [C.dist_self] at this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y' => c * C.dist y y' * ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol)
      (𝓝 y) (𝓝 0) := by
    simpa using (hd.const_mul c).mul_const (∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hd.eventually (Iic_mem_nhds zero_lt_one)] with y' hy'
  rw [norm_sub_rev]
  exact h f hf y y' hy'

theorem Jraw_congr_ae (c : ℂ) {f g : V → Lam V} (h : f =ᵐ[C.vol] g) :
    (C.Jraw (c, f)).1 = (C.Jraw (c, g)).1 ∧ (C.Jraw (c, f)).2 =ᵐ[C.vol] (C.Jraw (c, g)).2 := by
  rw [C.Jraw_eq, C.Jraw_eq, C.Kraw_congr_ae h, C.Eraw_congr_ae h, C.E0raw_congr_ae h]
  exact ⟨rfl, EventuallyEq.rfl⟩

theorem Jraw_add {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (c c' : ℂ) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    (C.Jraw (c + c', f + g)).1 = (C.Jraw (c, f)).1 + (C.Jraw (c', g)).1 ∧
      (C.Jraw (c + c', f + g)).2 =ᵐ[C.vol] (C.Jraw (c, f)).2 + (C.Jraw (c', g)).2 := by
  have hp : 1 ≤ p := hz.1.le
  rw [C.Jraw_eq, C.Jraw_eq, C.Jraw_eq, C.Eraw_add s p hp hf hg, C.E0raw_add s p hp hf hg,
    C.Iraw_add (C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt hp hz.2.1 hf))
      (C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt hp hz.2.1 hg))]
  refine ⟨rfl, ?_⟩
  filter_upwards [C.Kraw_add s p hp hf hg] with A hA
  simp only [Pi.add_apply] at hA ⊢
  rw [hA]
  abel

theorem Jraw_smul (a c : ℂ) (f : V → Lam V) : C.Jraw (a * c, a • f) = a • C.Jraw (c, f) := by
  rw [C.Jraw_eq, C.Jraw_eq, C.Kraw_smul, C.Eraw_smul, C.E0raw_smul, C.Iraw_smul, Prod.smul_mk,
    smul_add]

theorem ofReal_le_ofReal_abs_mul {a c I : ℝ} (hI : 0 ≤ I) (h : a ≤ c * I) :
    ENNReal.ofReal a ≤ ENNReal.ofReal |c| * ENNReal.ofReal I := by
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]
  exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hI))

theorem Jraw_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K) (hKr : ∀ z ∈ K, C.region z.1 z.2) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ (c : ℂ) (f : V → Lam V), MemLp (fun A => wt z.1 A • f A) z.2 C.vol →
      MemLp (fun A => wt z.1 A • (C.Jraw (c, f)).2 A) z.2 C.vol ∧
      ‖(C.Jraw (c, f)).1‖ ≤ M * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal ∧
      (eLpNorm (fun A => wt z.1 A • (C.Jraw (c, f)).2 A) z.2 C.vol).toReal ≤
        M * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal := by
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨c0, r0, h0⟩ := C.E0raw_local
  obtain ⟨cK, rK, hcK, hrK, hKb⟩ := C.Kraw_bound
  obtain ⟨cE, rE, hcE, hrE, hEb⟩ := C.Eraw_bound
  obtain ⟨cl, rl, hl⟩ := C.Eraw_local
  obtain ⟨MI, hMI, hIb⟩ := C.Iraw_bound K hK hKr
  have hball : ∀ R : ℝ, max 1 (C.vol {z : V | ‖z‖ ≤ R}) ≠ ∞ := fun R =>
    (max_lt ENNReal.one_lt_top (C.vol_normBall_ne_top R).lt_top).ne
  set N0 : ℝ≥0∞ := ENNReal.ofReal |c0| *
    (ENNReal.ofReal (Real.exp (S * |r0|)) * max 1 (C.vol {z | ‖z‖ ≤ |r0|})) with hN0
  set Gc : ℝ≥0∞ := ENNReal.ofReal |cl| *
    (ENNReal.ofReal (Real.exp (S * (1 + |rl|))) * max 1 (C.vol {z | ‖z‖ ≤ 1 + |rl|})) with hGc
  set N2 : ℝ≥0∞ := ENNReal.ofReal (cK * Real.exp (S * rK)) +
    MI * (Gc + ENNReal.ofReal (cE * Real.exp (S * rE))) with hN2
  have hN0t : N0 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hball _))
  have hGct : Gc ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hball _))
  have hN2t : N2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hMI (ENNReal.add_ne_top.2 ⟨hGct, ENNReal.ofReal_ne_top⟩)⟩
  have hNt : N0 + N2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hN0t, hN2t⟩
  refine ⟨(N0 + N2).toReal, fun z hz c f hf => ?_⟩
  have hp1 : 1 ≤ z.2 := (hKr z hz).1.le
  have hpt : z.2 ≠ ∞ := (hKr z hz).2.1
  have hsS : |z.1| ≤ S := by simpa [Real.norm_eq_abs] using hS z hz
  set F := eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol with hF
  have hFt : F ≠ ∞ := hf.ne
  have hfa := C.aesm_of_memLp_wt hf
  have hfl := C.locallyIntegrable_of_memLp_wt hp1 hpt hf
  have hE0 : ENNReal.ofReal ‖C.E0raw f‖ ≤ N0 * F := by
    have hI0 : 0 ≤ ∫ w in {w : V | ‖w‖ ≤ r0}, ‖f w‖ ∂C.vol :=
      integral_nonneg fun _ => norm_nonneg _
    refine (ofReal_le_ofReal_abs_mul hI0 (h0 f hfl)).trans ?_
    rw [hN0, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    exact C.ofReal_integral_norm_le_of_memLp_wt hp1 hpt hsS hf (B := {w : V | ‖w‖ ≤ r0})
      fun w hw => (show ‖w‖ ≤ r0 from hw).trans (le_abs_self r0)
  have hG : ∀ x : V, ‖x‖ ≤ 1 → ‖C.Eraw f x‖ₑ ≤ Gc * F := by
    intro x hx
    have hI0 : 0 ≤ ∫ w in {w : V | C.dist x w ≤ rl}, ‖f w‖ ∂C.vol :=
      integral_nonneg fun _ => norm_nonneg _
    rw [← ofReal_norm]
    refine (ofReal_le_ofReal_abs_mul hI0 (hl f hfl x)).trans ?_
    rw [hGc, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine C.ofReal_integral_norm_le_of_memLp_wt hp1 hpt hsS hf (B := {w : V | C.dist x w ≤ rl})
      fun w hw => ?_
    have hw' : C.dist x w ≤ rl := hw
    show ‖w‖ ≤ 1 + |rl|
    rw [← C.dist_zero_left w]
    calc C.dist 0 w ≤ C.dist 0 x + C.dist x w := C.dist_triangle 0 x w
      _ ≤ 1 + |rl| := by rw [C.dist_zero_left]; linarith [le_abs_self rl]
  obtain ⟨_, hKe⟩ := hKb z.1 z.2 f hp1 hpt hfa
  obtain ⟨_, hEe⟩ := hEb z.1 z.2 f hp1 hpt hfa
  have hEc := C.continuous_Eraw hfl
  have hIe := hIb z hz (C.Eraw f) (Gc * F) hEc hG
  have hJ : (fun A => wt z.1 A • (C.Jraw (c, f)).2 A) =
      (fun A => wt z.1 A • C.Kraw f A) + (fun A => wt z.1 A • C.Iraw (C.Eraw f) A) := by
    funext A
    simp [C.Jraw_eq, smul_add]
  have hKe' : eLpNorm (fun A => wt z.1 A • C.Kraw f A) z.2 C.vol ≤
      ENNReal.ofReal (cK * Real.exp (S * rK)) * F :=
    hKe.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsS hrK)) hcK)) _)
  have hEe' : eLpNorm (fun A => wt z.1 A • C.Eraw f A) z.2 C.vol ≤
      ENNReal.ofReal (cE * Real.exp (S * rE)) * F :=
    hEe.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsS hrE)) hcE)) _)
  have hJe : eLpNorm (fun A => wt z.1 A • (C.Jraw (c, f)).2 A) z.2 C.vol ≤ N2 * F := by
    rw [hJ]
    calc _ ≤ eLpNorm (fun A => wt z.1 A • C.Kraw f A) z.2 C.vol +
          eLpNorm (fun A => wt z.1 A • C.Iraw (C.Eraw f) A) z.2 C.vol := eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal (cK * Real.exp (S * rK)) * F +
          MI * (Gc * F + ENNReal.ofReal (cE * Real.exp (S * rE)) * F) :=
        add_le_add hKe' (hIe.trans (mul_le_mul_right (add_le_add le_rfl hEe') _))
      _ = N2 * F := by
        rw [hN2]
        ring
  refine ⟨hJe.trans_lt (ENNReal.mul_lt_top hN2t.lt_top hFt.lt_top), ?_, ?_⟩
  · rw [← ENNReal.toReal_mul, ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hNt hFt),
      C.Jraw_eq]
    exact hE0.trans (mul_le_mul_left le_self_add F)
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hNt hFt) (hJe.trans (mul_le_mul_left le_add_self F))

end Chart

end Bost.Lafforgue

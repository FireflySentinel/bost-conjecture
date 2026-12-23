module

public import Bost.Lafforgue.Poincare.EquivariantFarLocal
public import Bost.Lafforgue.Poincare.EquivariantFarNear
public import Bost.Lafforgue.Poincare.Radial

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqf_geod_zero (u x : V) : C.geod u 0 x = u := by
  have h := C.smul_geod (C.sec u) 0 0 ((C.sec u)⁻¹ • x)
  rw [C.sec_smul_zero, smul_inv_smul, C.geod_zero_left, zero_smul, C.sec_smul_zero] at h
  exact h.symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqf_norm_geod_le (u x : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖C.geod u t x‖ ≤ 2 * ‖u‖ + ‖x‖ := by
  have h1 : C.dist u (C.geod u t x) = t * C.dist u x := by
    have := C.dist_geod u x 0 t ⟨le_rfl, zero_le_one⟩ ht
    rwa [C.eqf_geod_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
  have h2 : C.dist u x ≤ ‖u‖ + ‖x‖ := by
    have := C.dist_triangle u 0 x
    rwa [C.dist_comm u 0, C.dist_zero_left, C.dist_zero_left] at this
  have h3 : t * C.dist u x ≤ C.dist u x := by
    have h0 : 0 ≤ C.dist u x := by
      have := C.dist_triangle u x u
      rw [C.dist_self, C.dist_comm x u] at this
      linarith
    exact mul_le_of_le_one_left h0 ht.2
  have := C.dist_triangle 0 u (C.geod u t x)
  rw [C.dist_zero_left, C.dist_zero_left] at this
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqf_unfrm_eq_zero {y : V → Lam V} {A : V} (h : y A = 0) (j : ℕ) : C.unfrm y j A = 0 := by
  by_cases hj : j < Module.finrank ℝ V + 1
  · rw [C.unfrm_apply_of_lt y hj, h]
    simp [zero_comp_alt]
  · exact C.unfrm_apply_of_not_lt y hj A

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqf_frmT_radialAt_eq_zero (u : V) {y : V → Lam V} (x : V)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, y (C.geod u t x) = 0) : C.frmT (C.radialAt u (C.unfrm y)) x = 0 := by
  have hk : ∀ k, C.radialAt u (C.unfrm y) k x = 0 := by
    intro k
    simp only [radialAt]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Alt V k)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [C.eqf_unfrm_eq_zero (h t ht), ContinuousAlternatingMap.curryLeft_zero, zero_comp_alt]
  simp [frmT, frm, hk, zero_comp_alt]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqf_continuous_radialAt (u : V) {y : V → Lam V} (hy : Continuous y) :
    Continuous (C.frmT (C.radialAt u (C.unfrm y))) := by
  have hpair : Continuous fun p : V × ℝ => (u, p.2, p.1) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  have hrad : ∀ k : ℕ, Continuous (C.radialAt u (C.unfrm y) k) := by
    intro k
    have hω := C.continuous_unfrm hy (k + 1)
    have hg : Continuous fun p : V × ℝ => C.geod u p.2 p.1 :=
      C.contDiff_geod.continuous.comp hpair
    have hdt : Continuous fun p : V × ℝ => fderiv ℝ (fun s => C.geod u s p.1) p.2 := by
      have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (Function.uncurry fun (p : V × ℝ × V) (s : ℝ) => C.geod p.1 s p.2.2) :=
        C.contDiff_geod.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
      exact (h.fderiv (n := 0) contDiff_snd.fst (by simp)).continuous.comp hpair
    have hdx : Continuous fun p : V × ℝ => fderiv ℝ (fun z => C.geod u p.2 z) p.1 := by
      have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (Function.uncurry fun (p : V × ℝ × V) (z : V) => C.geod p.1 p.2.1 z) :=
        C.contDiff_geod.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
      exact (h.fderiv (n := 0) contDiff_snd.snd (by simp)).continuous.comp hpair
    have h2 := ContinuousAlternatingMap.curryLeftLI.continuous.comp (hω.comp hg)
    have h3 := h2.clm_apply (hdt.clm_apply (continuous_const (y := (1 : ℝ))))
    have h4 : Continuous fun p : V × ℝ => (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (fderiv ℝ (fun z => C.geod u p.2 z) p.1) : Alt V k →L[ℝ] Alt V k) :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp hdx
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ((C.unfrm y (k + 1) (C.geod u t x)).curryLeft
        (fderiv ℝ (fun s => C.geod u s x) t 1)).compContinuousLinearMap
          (fderiv ℝ (fun z => C.geod u t z) x)) (h4.clm_apply h3) 0 1
  show Continuous fun x => WithLp.toLp 2 fun k : Fin (Module.finrank ℝ V + 1) =>
    toFib V k ((C.radialAt u (C.unfrm y) k x).compContinuousLinearMap
      ((C.frame x).symm : V →L[ℝ] V))
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => ?_)
  have hL : Continuous fun x => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((C.frame x).symm : V →L[ℝ] V) : Alt V k →L[ℝ] Alt V k) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      C.contDiff_frame_symm.continuous
  exact (continuous_toFib _).comp (hL.clm_apply (hrad k))

theorem far_field_core (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (ρ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ u : V, ‖u‖ ≤ ρ₀ → ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → (∀ A, ‖A‖ ≤ N → f A = 0) →
      eLpNorm (fun A => wt z.1 A • (C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) A -
          C.Iraw (C.Eraw f) A)) z.2 C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol := by
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨cE, rE, hcE, hrE, hEb⟩ := C.Eraw_bound
  obtain ⟨rp, hrp⟩ := C.Eraw_propagation
  obtain ⟨η, hη, MT, hMT, hT⟩ := C.tailR_bound K hK hKr ρ₀
  obtain ⟨c, hc, hnear⟩ := C.near_pointwise
  set B : ℝ≥0∞ := ENNReal.ofReal c * MT * ENNReal.ofReal (cE * Real.exp (S * rE)) with hB
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMT)
    ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun R : ℝ => 2 * B.toReal * Real.exp (-(η * R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => η * R) atTop atTop := tendsto_id.const_mul_atTop hη
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * B.toReal)
    simpa [Function.comp_def] using h2
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (hlim.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  set R := max R1 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hRs : 2 * B.toReal * Real.exp (-(η * R)) ≤ ε / 2 := hR1 R (le_max_left _ _)
  obtain ⟨r, hr⟩ := hnear R ρ₀ hR0
  obtain ⟨ML, hMLt, hL⟩ := C.local_avg_bound r S
  set ε' : ℝ := ε / 2 / (ML.toReal + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨N1, hN1⟩ := hr ε' hε'
  refine ⟨2 * |ρ₀| + |N1| + |rp| + 1, fun u hu z hz f hf hfN => ?_⟩
  have hρ0 : 0 ≤ ρ₀ := (norm_nonneg u).trans hu
  have hp1 : 1 ≤ z.2 := (hKr z hz).1.le
  have hpt : z.2 ≠ ∞ := (hKr z hz).2.1
  have hp0 : 0 < z.2 := zero_lt_one.trans_le hp1
  have hsS : |z.1| ≤ S := by simpa [Real.norm_eq_abs] using hS z hz
  set F := eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol with hF
  have hfa := C.aesm_of_memLp_wt hf
  have hfl := C.locallyIntegrable_of_memLp_wt hp1 hpt hf
  set y := C.Eraw f with hydef
  have hyc : Continuous y := C.continuous_Eraw hfl
  have hy0 : ∀ w : V, ‖w‖ ≤ 2 * |ρ₀| + |N1| + 1 → y w = 0 := by
    intro w hw
    refine hrp f w fun z' hz' => hfN z' ?_
    have := C.dist_triangle 0 w z'
    rw [C.dist_zero_left, C.dist_zero_left] at this
    linarith [le_abs_self rp]
  have hyT : ∀ w : V, ‖w‖ ≤ ρ₀ + 1 → y w = 0 := fun w hw =>
    hy0 w (by linarith [le_abs_self ρ₀, abs_nonneg N1])
  have hD0 : ∀ x : V, ‖x‖ < N1 →
      C.frmT (C.radialAt u (C.unfrm y)) x - C.Iraw y x = 0 := by
    intro x hx
    have hu' : C.frmT (C.radialAt u (C.unfrm y)) x = 0 :=
      C.eqf_frmT_radialAt_eq_zero u x fun t ht => hy0 _
        ((C.eqf_norm_geod_le u x ht).trans (by linarith [le_abs_self ρ₀, le_abs_self N1]))
    have hb0 : 2 * ‖(0 : V)‖ + ‖x‖ ≤ 2 * |ρ₀| + |N1| + 1 := by
      rw [norm_zero]
      linarith [abs_nonneg ρ₀, le_abs_self N1]
    have h0' : C.Iraw y x = 0 :=
      C.eqf_frmT_radialAt_eq_zero 0 x fun t ht => hy0 _ ((C.eqf_norm_geod_le 0 x ht).trans hb0)
    rw [hu', h0', sub_zero]
  set Loc : V → ℝ≥0∞ := fun x => ENNReal.ofReal (wt z.1 x) *
    ∫⁻ w in {w | C.dist x w ≤ r}, ‖f w‖ₑ ∂C.vol with hLoc
  set Tu : V → ℝ≥0∞ := fun x => ENNReal.ofReal (wt z.1 x) * C.tailR u R y x with hTu
  set T0 : V → ℝ≥0∞ := fun x => ENNReal.ofReal (wt z.1 x) * C.tailR 0 R y x with hT0
  have hwc : Continuous fun A : V => wt z.1 A := by
    unfold wt
    fun_prop
  have hDa : AEStronglyMeasurable (fun A => wt z.1 A • (C.frmT (C.radialAt u (C.unfrm y)) A -
      C.Iraw y A)) C.vol :=
    (hwc.smul ((C.eqf_continuous_radialAt u hyc).sub (C.continuous_Iraw hyc))).aestronglyMeasurable
  have hpt' : ∀ x : V, ‖wt z.1 x • (C.frmT (C.radialAt u (C.unfrm y)) x - C.Iraw y x)‖ₑ ≤
      ENNReal.ofReal ε' * Loc x + ENNReal.ofReal c * Tu x + ENNReal.ofReal c * T0 x := by
    intro x
    have hw0 : 0 ≤ wt z.1 x := (Real.exp_pos _).le
    rw [enorm_smul, Real.enorm_of_nonneg hw0]
    by_cases hx : N1 ≤ ‖x‖
    · refine (mul_le_mul_right (hN1 f hfl u x hu hx) _).trans (le_of_eq ?_)
      simp only [hLoc, hTu, hT0]
      ring
    · rw [hD0 x (not_le.1 hx), show ‖(0 : Lam V)‖ₑ = 0 from enorm_zero, mul_zero]
      exact zero_le
  have hLb : eLpNorm Loc z.2 C.vol ≤ ML * F := hL z.1 z.2 hsS hp1 hpt f hfa
  have hyb : eLpNorm (fun A => wt z.1 A • y A) z.2 C.vol ≤
      ENNReal.ofReal (cE * Real.exp (S * rE)) * F :=
    (hEb z.1 z.2 f hp1 hpt hfa).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsS hrE)) hcE)) _)
  have hTub : eLpNorm Tu z.2 C.vol ≤ MT * ENNReal.ofReal (Real.exp (-(η * R))) *
      (ENNReal.ofReal (cE * Real.exp (S * rE)) * F) :=
    (hT R hR0 u hu z hz y hyc hyT).trans (mul_le_mul_right hyb _)
  have hT0b : eLpNorm T0 z.2 C.vol ≤ MT * ENNReal.ofReal (Real.exp (-(η * R))) *
      (ENNReal.ofReal (cE * Real.exp (S * rE)) * F) :=
    (hT R hR0 0 (by rwa [norm_zero]) z hz y hyc hyT).trans (mul_le_mul_right hyb _)
  have hML : ENNReal.ofReal ε' * ML ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hMLt, ← ENNReal.ofReal_mul hε'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM0 : 0 ≤ ML.toReal := ENNReal.toReal_nonneg
    rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hTT : ENNReal.ofReal c * (MT * ENNReal.ofReal (Real.exp (-(η * R))) *
      (ENNReal.ofReal (cE * Real.exp (S * rE)) * F)) * 2 ≤ ENNReal.ofReal (ε / 2) * F := by
    have e1 : ENNReal.ofReal c * (MT * ENNReal.ofReal (Real.exp (-(η * R))) *
        (ENNReal.ofReal (cE * Real.exp (S * rE)) * F)) * 2 =
        2 * B * ENNReal.ofReal (Real.exp (-(η * R))) * F := by
      rw [hB]
      ring
    have e2 : 2 * B * ENNReal.ofReal (Real.exp (-(η * R))) =
        ENNReal.ofReal (2 * B.toReal * Real.exp (-(η * R))) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * B.toReal),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hBt,
        ENNReal.ofReal_ofNat]
    rw [e1, e2]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hRs) _
  calc eLpNorm (fun A => wt z.1 A • (C.frmT (C.radialAt u (C.unfrm y)) A - C.Iraw y A)) z.2 C.vol
      ≤ eLpNorm (fun x => ENNReal.ofReal ε' * Loc x + ENNReal.ofReal c * Tu x +
          ENNReal.ofReal c * T0 x) z.2 C.vol := eLpNorm_mono_enorm hDa fun x => (hpt' x).trans
            (le_of_eq (enorm_eq_self _).symm)
    _ ≤ eLpNorm (fun x => ENNReal.ofReal ε' * Loc x) z.2 C.vol +
          eLpNorm (fun x => ENNReal.ofReal c * Tu x) z.2 C.vol +
          eLpNorm (fun x => ENNReal.ofReal c * T0 x) z.2 C.vol :=
        (eLpNorm_add_le hp1).trans (add_le_add_left (eLpNorm_add_le hp1) _)
    _ = ENNReal.ofReal ε' * eLpNorm Loc z.2 C.vol + ENNReal.ofReal c * eLpNorm Tu z.2 C.vol +
          ENNReal.ofReal c * eLpNorm T0 z.2 C.vol := by
        rw [eLpNorm_const_mul_ennreal_of_pos hp0, eLpNorm_const_mul_ennreal_of_pos hp0,
          eLpNorm_const_mul_ennreal_of_pos hp0]
    _ ≤ ENNReal.ofReal ε' * (ML * F) + ENNReal.ofReal c * (MT * ENNReal.ofReal
          (Real.exp (-(η * R))) * (ENNReal.ofReal (cE * Real.exp (S * rE)) * F)) +
          ENNReal.ofReal c * (MT * ENNReal.ofReal (Real.exp (-(η * R))) *
            (ENNReal.ofReal (cE * Real.exp (S * rE)) * F)) := by
        gcongr
    _ = ENNReal.ofReal ε' * ML * F + ENNReal.ofReal c * (MT * ENNReal.ofReal
          (Real.exp (-(η * R))) * (ENNReal.ofReal (cE * Real.exp (S * rE)) * F)) * 2 := by
        ring
    _ ≤ ENNReal.ofReal (ε / 2) * F + ENNReal.ofReal (ε / 2) * F :=
        add_le_add (mul_le_mul_left hML _) hTT
    _ = ENNReal.ofReal ε * F := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end Chart

end Bost.Lafforgue

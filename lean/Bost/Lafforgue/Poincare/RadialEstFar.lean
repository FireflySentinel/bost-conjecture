module

public import Bost.Lafforgue.Poincare.RadialEstCalc

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

theorem far_real (n1 : ℕ) (b s p ε t ρ c1 : ℝ) (ht : 0 < t) :
    (t * c1 * Real.exp (b * (t⁻¹ * ρ) - b * ρ)) ^ n1 *
        (Real.exp (-(s * p) * (t⁻¹ * ρ)) *
          (t⁻¹ * ρ * Real.exp (ε * (p - 1) * (t⁻¹ * ρ) * (1 - t)))) =
      t ^ (n1 + 1) * (Real.exp (-(s * p) * ρ) * (c1 ^ n1 * (ρ * (t ^ 2)⁻¹ *
        Real.exp (-((s * p - ε * (p - 1) - n1 * b) * ρ * (t⁻¹ - 1)))))) := by
  have h : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have hexp : (n1 : ℝ) * (b * (t⁻¹ * ρ) - b * ρ) + -(s * p) * (t⁻¹ * ρ) +
      ε * (p - 1) * (t⁻¹ * ρ) * (1 - t) =
      -(s * p) * ρ + -((s * p - ε * (p - 1) - n1 * b) * ρ * (t⁻¹ - 1)) := by
    linear_combination (-(ε * (p - 1) * ρ)) * h
  calc (t * c1 * Real.exp (b * (t⁻¹ * ρ) - b * ρ)) ^ n1 *
        (Real.exp (-(s * p) * (t⁻¹ * ρ)) *
          (t⁻¹ * ρ * Real.exp (ε * (p - 1) * (t⁻¹ * ρ) * (1 - t))))
      = t ^ n1 * c1 ^ n1 * t⁻¹ * ρ * (Real.exp ((n1 : ℝ) * (b * (t⁻¹ * ρ) - b * ρ)) *
          Real.exp (-(s * p) * (t⁻¹ * ρ)) *
            Real.exp (ε * (p - 1) * (t⁻¹ * ρ) * (1 - t))) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        ring
    _ = t ^ n1 * c1 ^ n1 * t⁻¹ * ρ * Real.exp (-(s * p) * ρ +
          -((s * p - ε * (p - 1) - n1 * b) * ρ * (t⁻¹ - 1))) := by
        rw [← Real.exp_add, ← Real.exp_add, hexp]
    _ = _ := by
        rw [Real.exp_add]
        field_simp
        ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ofReal_wt_rpow (s p : ℝ) (hp : 0 ≤ p) (x : V) :
    ENNReal.ofReal (wt s x) ^ p = ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) := by
  rw [wt, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp, ← Real.exp_mul]
  congr 2
  ring

omit [FiniteDimensional ℝ V] in
theorem far_stepA {s p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (Y : V → ℝ≥0∞) (hY : Measurable Y)
    (x : V) :
    (ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, Y (t • x))) ^ p ≤
      ENNReal.ofReal ((1 / ε) ^ (p - 1)) * ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
          (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hum : Measurable fun t : ℝ => Y (t • x) * ENNReal.ofReal (Real.exp (ε * ‖x‖ * (1 - t))) :=
    (hY.comp (measurable_id.smul_const x)).mul
      (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop)))
  have hwm : Measurable fun t : ℝ => ENNReal.ofReal (‖x‖ * Real.exp (-(ε * ‖x‖ * (1 - t)))) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have huw : ∀ t : ℝ, Y (t • x) * ENNReal.ofReal (Real.exp (ε * ‖x‖ * (1 - t))) *
      ENNReal.ofReal (‖x‖ * Real.exp (-(ε * ‖x‖ * (1 - t)))) = ‖x‖ₑ * Y (t • x) := by
    intro t
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one, mul_comm, ofReal_norm]
  have hupw : ∀ t : ℝ, (Y (t • x) * ENNReal.ofReal (Real.exp (ε * ‖x‖ * (1 - t)))) ^ p *
      ENNReal.ofReal (‖x‖ * Real.exp (-(ε * ‖x‖ * (1 - t)))) =
      ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p := by
    intro t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le, ← Real.exp_mul, mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    congr 2
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hint : ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, Y (t • x) = ∫⁻ t in Ioc (0 : ℝ) 1,
      Y (t • x) * ENNReal.ofReal (Real.exp (ε * ‖x‖ * (1 - t))) *
        ENNReal.ofReal (‖x‖ * Real.exp (-(ε * ‖x‖ * (1 - t)))) := by
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    exact lintegral_congr fun t => (huw t).symm
  have hw1 := lintegral_exp_weight_le ‖x‖ ε (norm_nonneg _) hε
  have hH := lintegral_mul_rpow_le (volume.restrict (Ioc (0 : ℝ) 1)) hp hum.aemeasurable
    hwm.aemeasurable
  simp only [hupw] at hH
  rw [hint, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ofReal_wt_rpow s p hp0.le x,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) * (∫⁻ t in Ioc (0 : ℝ) 1,
        Y (t • x) * ENNReal.ofReal (Real.exp (ε * ‖x‖ * (1 - t))) *
          ENNReal.ofReal (‖x‖ * Real.exp (-(ε * ‖x‖ * (1 - t))))) ^ p
      ≤ ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
          ((∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) *
            Y (t • x) ^ p) * ENNReal.ofReal (1 / ε) ^ (p - 1)) := by
        gcongr
        exact hH.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        ring

theorem far_stepD {c1 δ : ℝ} (n1 : ℕ) (hc1 : 0 < c1) (hδ : 0 < δ) (a : ℝ≥0∞) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, a * ENNReal.ofReal (c1 ^ n1 *
        (ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1))))) ≤
      a * ENNReal.ofReal (c1 ^ n1 / δ) := by
  have hgm : Measurable fun t : ℝ => ENNReal.ofReal (c1 ^ n1 *
      (ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1))))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_const_mul a hgm]
  gcongr
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (c1 ^ n1 *
        (ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1)))))
      = ENNReal.ofReal (c1 ^ n1) * ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1)))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t => ENNReal.ofReal_mul (pow_nonneg hc1.le _)
    _ ≤ ENNReal.ofReal (c1 ^ n1) * ENNReal.ofReal (1 / δ) := by
        gcongr
        exact lintegral_sing_weight_le ρ δ hρ hδ
    _ = ENNReal.ofReal (c1 ^ n1 / δ) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hc1.le _), mul_one_div]

namespace Chart

variable (C : Chart V Q)

theorem lintegral_vol_eq (g : V → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂C.vol = ∫⁻ x, ENNReal.ofReal |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
      g x ∂volume :=
  lintegral_withDensity_eq_lintegral_mul volume C.measurable_dens hg

omit [MeasurableSpace V] [BorelSpace V] in
theorem far_pointC {s p ε b c1 δ t : ℝ} (hp : 1 < p) (hb : b = Real.sqrt C.curv)
    (hc1 : c1 = (1 - Real.exp (-(2 * b)))⁻¹)
    (hδ : δ = s * p - ε * (p - 1) - ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * b)
    (ht : t ∈ Ioc (0 : ℝ) 1) (Y : V → ℝ≥0∞) (hY1 : ∀ z : V, ‖z‖ ≤ 1 → Y z = 0) (z : V) :
    ENNReal.ofReal |LinearMap.det ((C.frame (t⁻¹ • z) : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        (ENNReal.ofReal (Real.exp (-(s * p) * ‖t⁻¹ • z‖)) *
          (ENNReal.ofReal (‖t⁻¹ • z‖ * Real.exp (ε * (p - 1) * ‖t⁻¹ • z‖ * (1 - t))) *
            Y (t • t⁻¹ • z) ^ p)) ≤
      ENNReal.ofReal |LinearMap.det ((C.frame z : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
          ((ENNReal.ofReal (wt s z) * Y z) ^ p *
            ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
              (‖z‖ * (t ^ 2)⁻¹ * Real.exp (-(δ * ‖z‖ * (t⁻¹ - 1)))))) *
        ENNReal.ofReal (t ^ Module.finrank ℝ V) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := ht.1
  have hsm : t • t⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  rw [hsm]
  by_cases hz : ‖z‖ ≤ 1
  · rw [hY1 z hz, ENNReal.zero_rpow_of_pos hp0]
    simp
  push Not at hz
  have hbpos : 0 < b := hb ▸ Real.sqrt_pos.2 C.curv_pos
  have hc1pos : 0 < c1 := by
    have : Real.exp (-(2 * b)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [hc1]
    exact inv_pos.2 (by linarith)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have : Nontrivial V := ⟨⟨z, 0, hz0⟩⟩
  set n1 := Module.finrank ℝ V - 1 with hn1
  have hn : Module.finrank ℝ V = n1 + 1 := (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm
  have hA : t⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero ht0.ne') hz0
  have hnorm : ‖t⁻¹ • z‖ = t⁻¹ * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
  have hdet := C.abs_det_frame_le_mul (t⁻¹ • z) hA t ht
  rw [hsm, hnorm, show t * (t⁻¹ * ‖z‖) = ‖z‖ by field_simp, ← hb] at hdet
  have hsinh := sinh_le_mul_sinh b (b * (t⁻¹ * ‖z‖)) (b * ‖z‖) hbpos (by nlinarith)
  rw [← hc1] at hsinh
  have hsY : 0 < Real.sinh (b * ‖z‖) := Real.sinh_pos_iff.2 (by positivity)
  have hR0 : 0 ≤ t * Real.sinh (b * (t⁻¹ * ‖z‖)) / Real.sinh (b * ‖z‖) := by
    have : 0 ≤ Real.sinh (b * (t⁻¹ * ‖z‖)) := Real.sinh_nonneg_iff.2 (by positivity)
    positivity
  have hR : t * Real.sinh (b * (t⁻¹ * ‖z‖)) / Real.sinh (b * ‖z‖) ≤
      t * c1 * Real.exp (b * (t⁻¹ * ‖z‖) - b * ‖z‖) := by
    rw [div_le_iff₀ hsY, mul_assoc t c1, mul_assoc t]
    exact mul_le_mul_of_nonneg_left hsinh ht0.le
  have hdet' : |LinearMap.det ((C.frame (t⁻¹ • z) : V →L[ℝ] V) : V →ₗ[ℝ] V)| ≤
      (t * c1 * Real.exp (b * (t⁻¹ * ‖z‖) - b * ‖z‖)) ^ n1 *
        |LinearMap.det ((C.frame z : V →L[ℝ] V) : V →ₗ[ℝ] V)| :=
    hdet.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR0 hR n1) (abs_nonneg _))
  have hRn : 0 ≤ (t * c1 * Real.exp (b * (t⁻¹ * ‖z‖) - b * ‖z‖)) ^ n1 :=
    pow_nonneg (mul_nonneg (mul_nonneg ht0.le hc1pos.le) (Real.exp_pos _).le) _
  have hreal := far_real n1 b s p ε t ‖z‖ c1 ht0
  rw [← hn, ← hδ] at hreal
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ofReal_wt_rpow s p hp0.le z, hnorm]
  calc ENNReal.ofReal |LinearMap.det ((C.frame (t⁻¹ • z) : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        (ENNReal.ofReal (Real.exp (-(s * p) * (t⁻¹ * ‖z‖))) *
          (ENNReal.ofReal (t⁻¹ * ‖z‖ * Real.exp (ε * (p - 1) * (t⁻¹ * ‖z‖) * (1 - t))) *
            Y z ^ p))
      ≤ ENNReal.ofReal ((t * c1 * Real.exp (b * (t⁻¹ * ‖z‖) - b * ‖z‖)) ^ n1 *
          |LinearMap.det ((C.frame z : V →L[ℝ] V) : V →ₗ[ℝ] V)|) *
        (ENNReal.ofReal (Real.exp (-(s * p) * (t⁻¹ * ‖z‖))) *
          (ENNReal.ofReal (t⁻¹ * ‖z‖ * Real.exp (ε * (p - 1) * (t⁻¹ * ‖z‖) * (1 - t))) *
            Y z ^ p)) := by
        gcongr
    _ = ENNReal.ofReal (|LinearMap.det ((C.frame z : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
          ((t * c1 * Real.exp (b * (t⁻¹ * ‖z‖) - b * ‖z‖)) ^ n1 *
            (Real.exp (-(s * p) * (t⁻¹ * ‖z‖)) *
              (t⁻¹ * ‖z‖ * Real.exp (ε * (p - 1) * (t⁻¹ * ‖z‖) * (1 - t)))))) * Y z ^ p := by
        rw [← mul_assoc (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hRn (abs_nonneg _))]
        congr 2
        ring
    _ = _ := by
        rw [hreal, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (pow_nonneg ht0.le _),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

theorem far_stepC {s p ε b c1 δ t : ℝ} (hp : 1 < p) (hb : b = Real.sqrt C.curv)
    (hc1 : c1 = (1 - Real.exp (-(2 * b)))⁻¹)
    (hδ : δ = s * p - ε * (p - 1) - ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * b)
    (ht : t ∈ Ioc (0 : ℝ) 1) (Y : V → ℝ≥0∞) (hY : Measurable Y)
    (hY1 : ∀ z : V, ‖z‖ ≤ 1 → Y z = 0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
        (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p) ∂C.vol ≤
      ∫⁻ z, (ENNReal.ofReal (wt s z) * Y z) ^ p *
        ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
          (‖z‖ * (t ^ 2)⁻¹ * Real.exp (-(δ * ‖z‖ * (t⁻¹ - 1))))) ∂C.vol := by
  have ht0 : 0 < t := ht.1
  have hHt : Measurable fun x : V => ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
      (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p) :=
    (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).mul
      ((ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).mul
        ((hY.comp (measurable_const_smul t)).pow_const p))
  have hBt : Measurable fun z : V => (ENNReal.ofReal (wt s z) * Y z) ^ p *
      ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
        (‖z‖ * (t ^ 2)⁻¹ * Real.exp (-(δ * ‖z‖ * (t⁻¹ - 1))))) :=
    (((ENNReal.measurable_ofReal.comp (show Continuous fun A : V => wt s A by unfold wt; fun_prop).measurable).mul hY).pow_const p).mul
      (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop)))
  rw [C.lintegral_vol_eq _ hHt, C.lintegral_vol_eq _ hBt]
  have hkm := C.measurable_dens.mul hHt
  have hmap := Measure.map_addHaar_smul (volume : Measure V) (inv_ne_zero ht0.ne')
  have habs : |((t⁻¹) ^ Module.finrank ℝ V)⁻¹| = t ^ Module.finrank ℝ V := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos ht0 _)]
  have e1 := lintegral_map hkm (measurable_const_smul t⁻¹ : Measurable fun z : V => t⁻¹ • z)
    (μ := volume)
  rw [hmap, lintegral_smul_measure, habs, smul_eq_mul] at e1
  have h2 := lintegral_mono (μ := volume)
    (C.far_pointC hp hb hc1 hδ ht Y hY1)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h2
  have h3 : ENNReal.ofReal (t ^ Module.finrank ℝ V) * ∫⁻ x, ENNReal.ofReal
        |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        (ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
          (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p))
        ∂volume ≤ _ := e1.le.trans h2
  rw [mul_comm] at h3
  have hτ0 : ENNReal.ofReal (t ^ Module.finrank ℝ V) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos ht0 _)).ne'
  exact (ENNReal.mul_le_mul_iff_left hτ0 ENNReal.ofReal_ne_top).1 h3

theorem far_bound {s p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hδ : 0 < s * p - ε * (p - 1) - ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv)
    (Y : V → ℝ≥0∞) (hY : Measurable Y) (hY1 : ∀ z : V, ‖z‖ ≤ 1 → Y z = 0) :
    ∫⁻ x, (ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, Y (t • x))) ^ p ∂C.vol ≤
      ENNReal.ofReal ((1 / ε) ^ (p - 1) *
        ((1 - Real.exp (-(2 * Real.sqrt C.curv)))⁻¹ ^ (Module.finrank ℝ V - 1) /
          (s * p - ε * (p - 1) - ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Real.sqrt C.curv))) *
        ∫⁻ z, (ENNReal.ofReal (wt s z) * Y z) ^ p ∂C.vol := by
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt C.curv := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (1 - Real.exp (-(2 * b)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = s * p - ε * (p - 1) - ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * b :=
    ⟨_, rfl⟩
  rw [← hb, ← hc1, ← hδdef]
  rw [← hb, ← hδdef] at hδ
  have hbpos : 0 < b := hb ▸ Real.sqrt_pos.2 C.curv_pos
  have hc1pos : 0 < c1 := by
    have : Real.exp (-(2 * b)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [hc1]
    exact inv_pos.2 (by linarith)
  have : SFinite C.vol := by
    unfold Chart.vol
    infer_instance
  have hHm : Measurable fun q : V × ℝ => ENNReal.ofReal (Real.exp (-(s * p) * ‖q.1‖)) *
      (ENNReal.ofReal (‖q.1‖ * Real.exp (ε * (p - 1) * ‖q.1‖ * (1 - q.2))) * Y (q.2 • q.1) ^ p) :=
    (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).mul
      ((ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).mul
        ((hY.comp (continuous_snd.smul continuous_fst).measurable).pow_const p))
  have hBm : Measurable fun q : ℝ × V => (ENNReal.ofReal (wt s q.2) * Y q.2) ^ p *
      ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
        (‖q.2‖ * (q.1 ^ 2)⁻¹ * Real.exp (-(δ * ‖q.2‖ * (q.1⁻¹ - 1))))) :=
    (((ENNReal.measurable_ofReal.comp ((show Continuous fun A : V => wt s A by unfold wt; fun_prop).measurable.comp measurable_snd)).mul
      (hY.comp measurable_snd)).pow_const p).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  calc ∫⁻ x, (ENNReal.ofReal (wt s x) * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, Y (t • x))) ^ p ∂C.vol
      ≤ ∫⁻ x, ENNReal.ofReal ((1 / ε) ^ (p - 1)) * (∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
            (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p))
          ∂C.vol :=
        lintegral_mono fun x => far_stepA hp hε Y hY x
    _ = ENNReal.ofReal ((1 / ε) ^ (p - 1)) * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x,
          ENNReal.ofReal (Real.exp (-(s * p) * ‖x‖)) *
            (ENNReal.ofReal (‖x‖ * Real.exp (ε * (p - 1) * ‖x‖ * (1 - t))) * Y (t • x) ^ p)
          ∂C.vol := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap hHm.aemeasurable
    _ ≤ ENNReal.ofReal ((1 / ε) ^ (p - 1)) * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z,
          (ENNReal.ofReal (wt s z) * Y z) ^ p * ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
            (‖z‖ * (t ^ 2)⁻¹ * Real.exp (-(δ * ‖z‖ * (t⁻¹ - 1))))) ∂C.vol := by
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht =>
          C.far_stepC hp hb hc1 hδdef ht Y hY hY1) _
    _ = ENNReal.ofReal ((1 / ε) ^ (p - 1)) * ∫⁻ z, (∫⁻ t in Ioc (0 : ℝ) 1,
          (ENNReal.ofReal (wt s z) * Y z) ^ p * ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) *
            (‖z‖ * (t ^ 2)⁻¹ * Real.exp (-(δ * ‖z‖ * (t⁻¹ - 1)))))) ∂C.vol := by
        congr 1
        exact lintegral_lintegral_swap hBm.aemeasurable
    _ ≤ ENNReal.ofReal ((1 / ε) ^ (p - 1)) * ∫⁻ z, (ENNReal.ofReal (wt s z) * Y z) ^ p *
          ENNReal.ofReal (c1 ^ (Module.finrank ℝ V - 1) / δ) ∂C.vol := by
        gcongr with z
        exact far_stepD _ hc1pos hδ _ (norm_nonneg z)
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (by positivity)]
        ring

end Chart

end Bost.Lafforgue

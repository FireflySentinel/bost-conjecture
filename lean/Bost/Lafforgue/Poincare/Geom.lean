module

public import Bost.Lafforgue.Poincare.Ops
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem abs_det_eq_one_of_norm_eq (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖) :
    |LinearMap.det (L : V →ₗ[ℝ] V)| = 1 := by
  have h := (⟨(L : V →ₗ[ℝ] V), hL⟩ : V →ₗᵢ[ℝ] V).normDet_eq_one
  rwa [LinearMap.normDet_eq_abs_det] at h

theorem abs_det_le_norm_pow (T : V →L[ℝ] V) :
    |LinearMap.det (T : V →ₗ[ℝ] V)| ≤ ‖T‖ ^ Module.finrank ℝ V := by
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have h1 := Measure.addHaar_image_linearMap (volume : Measure V) (T : V →ₗ[ℝ] V)
    (Metric.closedBall 0 1)
  have hsub : (T : V →ₗ[ℝ] V) '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 ‖T‖ := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.coe_coe] at hx ⊢
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * 1 := by gcongr
      _ = ‖T‖ := mul_one _
  have h2 := measure_mono (μ := (volume : Measure V)) hsub
  rw [h1, Measure.addHaar_closedBall' _ _ (norm_nonneg T)] at h2
  have hpos : 0 < volume (Metric.closedBall (0 : V) 1) :=
    Metric.measure_closedBall_pos _ _ one_pos
  have hfin : volume (Metric.closedBall (0 : V) 1) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have h3 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

omit [FiniteDimensional ℝ V] in
open scoped InnerProductSpace in
theorem det_eq_mul_minor {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ V) (L : V →ₗ[ℝ] V)
    (c : ℝ) (hL : L (b 0) = c • b 0) :
    LinearMap.det L = c * (Matrix.of fun i j : Fin m => ⟪b i.succ, L (b j.succ)⟫_ℝ).det := by
  have hM : ∀ i j, LinearMap.toMatrix b.toBasis b.toBasis L i j = ⟪b i, L (b j)⟫_ℝ := by
    intro i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hz : ∀ k : Fin m, LinearMap.toMatrix b.toBasis b.toBasis L k.succ 0 = 0 := by
    intro k
    rw [hM, hL, inner_smul_right, b.orthonormal.2 (Fin.succ_ne_zero k), mul_zero]
  have h0 : LinearMap.toMatrix b.toBasis b.toBasis L 0 0 = c := by
    rw [hM, hL, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0]
    ring
  have hsub : (LinearMap.toMatrix b.toBasis b.toBasis L).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin m => ⟪b i.succ, L (b j.succ)⟫_ℝ := by
    ext i j
    simp [hM]
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
    Fin.succAbove_zero, hsub, h0]
  simp [hz]

theorem exists_onb_zero {m : ℕ} (hm : Module.finrank ℝ V = m + 1) (e : V) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ V, b 0 = e := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (m + 1)) (by simpa using hm) (v := fun _ => e) (s := {0})
    ⟨fun _ => he, fun i j hij => (hij (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm))).elim⟩
  exact ⟨b, hb 0 rfl⟩

open scoped InnerProductSpace in
theorem abs_det_le_of_map_eq (F : V →L[ℝ] V) (e : V)
    (he : ‖e‖ = 1) (hFe : F e = e) {S : ℝ} (hS : 0 < S) (hF : ‖F‖ ≤ S) :
    |LinearMap.det (F : V →ₗ[ℝ] V)| ≤ S ^ (Module.finrank ℝ V - 1) := by
  have hne : e ≠ 0 := by
    rintro rfl
    simp at he
  have : Nontrivial V := ⟨⟨e, 0, hne⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ V = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨b, hb⟩ := exists_onb_zero hm e he
  let Qe : V →L[ℝ] V := (innerSL ℝ e).smulRight e
  let P : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - Qe
  let T : V →L[ℝ] V := S • Qe + P.comp (F.comp P)
  have hP : ∀ x, P x = x - ⟪e, x⟫_ℝ • e := fun x => rfl
  have hT : ∀ x, T x = S • (⟪e, x⟫_ℝ • e) + P (F (P x)) := fun x => rfl
  have hee : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have hPe : ∀ x, ⟪e, P x⟫_ℝ = 0 := by
    intro x
    rw [hP, inner_sub_right, inner_smul_right, hee]
    ring
  have hpyth : ∀ x, ‖x‖ ^ 2 = ⟪e, x⟫_ℝ ^ 2 + ‖P x‖ ^ 2 := by
    intro x
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (x := ⟪e, x⟫_ℝ • e) (y := P x)
      (by rw [real_inner_smul_left, hPe, mul_zero])
    have hx : ⟪e, x⟫_ℝ • e + P x = x := by rw [hP]; abel
    rw [hx, norm_smul, he, mul_one, Real.norm_eq_abs] at h
    nlinarith [sq_abs ⟪e, x⟫_ℝ]
  have hPle : ∀ x, ‖P x‖ ≤ ‖x‖ := by
    intro x
    have := hpyth x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ⟪e, x⟫_ℝ])
  have hTle : ‖T‖ ≤ S := by
    refine ContinuousLinearMap.opNorm_le_bound _ hS.le fun x => ?_
    have horth : ⟪S • (⟪e, x⟫_ℝ • e), P (F (P x))⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_left, hPe, mul_zero, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [← hT, norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hS] at h
    have h1 : ‖P (F (P x))‖ ≤ S * ‖P x‖ :=
      (hPle _).trans ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
    have h2 := hpyth x
    have h3 : 0 ≤ ‖P (F (P x))‖ := norm_nonneg _
    have h4 : ‖T x‖ ^ 2 ≤ (S * ‖x‖) ^ 2 := by
      have h5 : ‖P (F (P x))‖ ^ 2 ≤ (S * ‖P x‖) ^ 2 := pow_le_pow_left₀ h3 h1 2
      have h6 : |⟪e, x⟫_ℝ| ^ 2 = ⟪e, x⟫_ℝ ^ 2 := sq_abs _
      calc ‖T x‖ ^ 2 = S ^ 2 * |⟪e, x⟫_ℝ| ^ 2 + ‖P (F (P x))‖ ^ 2 := by rw [sq, h]; ring
        _ ≤ S ^ 2 * ⟪e, x⟫_ℝ ^ 2 + (S * ‖P x‖) ^ 2 := by rw [h6]; gcongr
        _ = (S * ‖x‖) ^ 2 := by rw [mul_pow S ‖x‖, h2]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
  have hTe : (T : V →ₗ[ℝ] V) (b 0) = S • b 0 := by
    rw [ContinuousLinearMap.coe_coe, hT, hb, hee, one_smul]
    have : P e = 0 := by rw [hP, hee, one_smul, sub_self]
    rw [this, map_zero, map_zero, add_zero]
  have hFe' : (F : V →ₗ[ℝ] V) (b 0) = (1 : ℝ) • b 0 := by
    rw [ContinuousLinearMap.coe_coe, hb, hFe, one_smul]
  have hminor : (Matrix.of fun i j : Fin m => ⟪b i.succ, (T : V →ₗ[ℝ] V) (b j.succ)⟫_ℝ) =
      Matrix.of fun i j : Fin m => ⟪b i.succ, (F : V →ₗ[ℝ] V) (b j.succ)⟫_ℝ := by
    ext i j
    have hj : ⟪e, b j.succ⟫_ℝ = 0 := by
      rw [← hb]
      exact b.orthonormal.2 (Fin.succ_ne_zero j).symm
    have hi : ⟪b i.succ, e⟫_ℝ = 0 := by
      rw [← hb]
      exact b.orthonormal.2 (Fin.succ_ne_zero i)
    simp only [Matrix.of_apply, ContinuousLinearMap.coe_coe]
    rw [hT, hj, zero_smul, smul_zero, zero_add, hP (b j.succ), hj, zero_smul, sub_zero, hP,
      inner_sub_right, inner_smul_right, hi, mul_zero, sub_zero]
  have hdT := det_eq_mul_minor b _ S hTe
  have hdF := det_eq_mul_minor b _ 1 hFe'
  rw [hminor] at hdT
  rw [one_mul] at hdF
  have hb1 := abs_det_le_norm_pow T
  rw [hdT, ← hdF, abs_mul, abs_of_pos hS, hm] at hb1
  have hb2 : S * |LinearMap.det (F : V →ₗ[ℝ] V)| ≤ S * S ^ m := by
    calc S * |LinearMap.det (F : V →ₗ[ℝ] V)| ≤ ‖T‖ ^ (m + 1) := hb1
      _ ≤ S ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hTle _
      _ = S * S ^ m := by ring
  rw [hm, Nat.add_sub_cancel]
  exact le_of_mul_le_mul_left hb2 hS

theorem sinh_div_le_exp {a : ℝ} (ha : 0 < a) : Real.sinh a / a ≤ Real.exp a := by
  rw [div_le_iff₀ ha, Real.sinh_eq]
  have h := Real.add_one_le_exp (-(2 * a))
  have h3 : Real.exp (-a) = Real.exp a * Real.exp (-(2 * a)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos a).le, Real.exp_pos a]

theorem integrable_exp_neg_norm [MeasurableSpace V] [BorelSpace V] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : V => Real.exp (-(δ * ‖x‖))) volume := by
  set N := Module.finrank ℝ V + 1 with hN
  have hr : (Module.finrank ℝ V : ℝ) < (N : ℝ) := by
    rw [hN]
    push_cast
    linarith
  have hfact : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  refine ((integrable_one_add_norm (μ := (volume : Measure V)) hr).const_mul
    ((N.factorial : ℝ) * Real.exp δ * (δ ^ N)⁻¹)).mono'
    ((by fun_prop : Continuous fun x : V => Real.exp (-(δ * ‖x‖))).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  have key : Real.exp (-(δ * ‖x‖)) * (δ * (1 + ‖x‖)) ^ N ≤ N.factorial * Real.exp δ := by
    have h1 := Real.pow_div_factorial_le_exp (δ * (1 + ‖x‖)) (by positivity) N
    rw [div_le_iff₀ hfact] at h1
    have he : Real.exp (δ * (1 + ‖x‖)) = Real.exp δ * Real.exp (δ * ‖x‖) := by
      rw [← Real.exp_add]
      ring_nf
    have he2 : Real.exp (-(δ * ‖x‖)) * Real.exp (δ * ‖x‖) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-(δ * ‖x‖)) * (δ * (1 + ‖x‖)) ^ N
        ≤ Real.exp (-(δ * ‖x‖)) * (Real.exp (δ * (1 + ‖x‖)) * N.factorial) := by gcongr
      _ = N.factorial * Real.exp δ * (Real.exp (-(δ * ‖x‖)) * Real.exp (δ * ‖x‖)) := by
          rw [he]
          ring
      _ = N.factorial * Real.exp δ := by rw [he2, mul_one]
  have hδN : 0 < δ ^ N := by positivity
  have h1N : 0 < (1 + ‖x‖) ^ N := by positivity
  rw [mul_pow] at key
  calc Real.exp (-(δ * ‖x‖))
      = Real.exp (-(δ * ‖x‖)) * (δ ^ N * (1 + ‖x‖) ^ N) * ((δ ^ N)⁻¹ * ((1 + ‖x‖) ^ N)⁻¹) := by
        field_simp
    _ ≤ N.factorial * Real.exp δ * ((δ ^ N)⁻¹ * ((1 + ‖x‖) ^ N)⁻¹) := by gcongr
    _ = N.factorial * Real.exp δ * (δ ^ N)⁻¹ * ((1 + ‖x‖) ^ N)⁻¹ := by ring

variable {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

include C in
theorem differentiable_act (g : Q) : Differentiable ℝ fun A : V => g • A :=
  (C.contDiff_smul g).differentiable (by simp)

theorem contDiff_geod_right (u : V) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => C.geod u t y :=
  C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem continuous_dist_left (y : V) : Continuous fun x => C.dist x y :=
  C.continuous_dist.comp (continuous_id.prodMk continuous_const)

theorem continuous_dist_right (x : V) : Continuous fun y => C.dist x y :=
  C.continuous_dist.comp (continuous_const.prodMk continuous_id)

theorem dist_eq_norm_inv_smul (B y : V) : C.dist B y = ‖(C.sec B)⁻¹ • y‖ := by
  have h := C.dist_smul (C.sec B) 0 ((C.sec B)⁻¹ • y)
  rw [C.sec_smul_zero, smul_inv_smul, C.dist_zero_left] at h
  exact h

theorem inv_sec_smul_self (B : V) : (C.sec B)⁻¹ • B = 0 := by
  have h := inv_smul_smul (C.sec B) (0 : V)
  rwa [C.sec_smul_zero] at h

theorem norm_fderiv_inv_sec (B w : V) :
    ‖fderiv ℝ (fun y : V => (C.sec B)⁻¹ • y) B w‖ = ‖C.frame B w‖ := by
  have h := C.norm_frame_fderiv_smul (C.sec B)⁻¹ B (C.frame B w)
  rwa [C.inv_sec_smul_self, C.frame_zero, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.refl_apply] at h

theorem tendsto_dist_div (B w : V) (c : ℝ → V) (hc : HasDerivAt c w 0) (hc0 : c 0 = B) :
    Tendsto (fun h => C.dist B (c h) / h) (𝓝[>] 0) (𝓝 ‖C.frame B w‖) := by
  have hψ : HasFDerivAt (fun y : V => (C.sec B)⁻¹ • y)
      (fderiv ℝ (fun y : V => (C.sec B)⁻¹ • y) B) (c 0) := by
    rw [hc0]
    exact (C.differentiable_act (C.sec B)⁻¹ B).hasFDerivAt
  have h1 := ((hψ.comp_hasDerivAt (0 : ℝ) hc).tendsto_slope_zero_right).norm
  rw [C.norm_fderiv_inv_sec] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, zero_add, hc0, C.inv_sec_smul_self, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hh, C.dist_eq_norm_inv_smul B (c h)]
  ring

theorem norm_frame_fderiv_geod_le (u x : V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(C.frame (C.geod u t x) : V →L[ℝ] V).comp
        ((fderiv ℝ (fun y => C.geod u t y) x).comp ((C.frame x).symm : V →L[ℝ] V))‖ ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht.1 fun w => ?_
  have hd : HasFDerivAt (fun y => C.geod u t y) (fderiv ℝ (fun y => C.geod u t y) x) x :=
    ((C.contDiff_geod_right u t).differentiable (by simp) x).hasFDerivAt
  set v := (C.frame x).symm w with hv
  have hline : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcurve : HasDerivAt (fun h : ℝ => C.geod u t (x + h • v))
      (fderiv ℝ (fun y => C.geod u t y) x v) 0 :=
    hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h1 := C.tendsto_dist_div (C.geod u t x) _ _ hcurve (by simp)
  have h2 := (C.tendsto_dist_div x _ _ hline (by simp)).const_mul t
  have hle := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (C.dist_geod_geod_le u x (x + h • v) t ht) hh.le)
  simpa [hv] using hle

theorem abs_det_frame_smul_mul (g : Q) (A : V) :
    |LinearMap.det ((C.frame (g • A) : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
      |LinearMap.det ((fderiv ℝ (fun B : V => g • B) A : V →L[ℝ] V) : V →ₗ[ℝ] V)| =
    |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| := by
  have h1 := abs_det_eq_one_of_norm_eq ((C.frame (g • A) : V →L[ℝ] V).comp
    ((fderiv ℝ (fun B : V => g • B) A).comp ((C.frame A).symm : V →L[ℝ] V)))
    fun v => C.norm_frame_fderiv_smul g A v
  have h2 : LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V) *
      LinearMap.det (((C.frame A).symm : V →L[ℝ] V) : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp]
    have hid : ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V).comp
        (((C.frame A).symm : V →L[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.id := by
      ext v
      simp
    rw [hid, LinearMap.det_id]
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    LinearMap.det_comp, abs_mul, abs_mul] at h1
  have h3 : |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
      |LinearMap.det (((C.frame A).symm : V →L[ℝ] V) : V →ₗ[ℝ] V)| = 1 := by
    rw [← abs_mul, h2, abs_one]
  calc _ = |LinearMap.det ((C.frame (g • A) : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        |LinearMap.det ((fderiv ℝ (fun B : V => g • B) A : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        (|LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
          |LinearMap.det (((C.frame A).symm : V →L[ℝ] V) : V →ₗ[ℝ] V)|) := by
          rw [h3, mul_one]
    _ = (|LinearMap.det ((C.frame (g • A) : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
        (|LinearMap.det ((fderiv ℝ (fun B : V => g • B) A : V →L[ℝ] V) : V →ₗ[ℝ] V)| *
          |LinearMap.det (((C.frame A).symm : V →L[ℝ] V) : V →ₗ[ℝ] V)|)) *
        |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| := by ring
    _ = _ := by rw [h1, one_mul]

theorem continuous_absDet : Continuous fun A : V =>
    |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| :=
  (ContinuousLinearMap.continuous_det.comp C.contDiff_frame.continuous).abs

theorem norm_frame_le (A : V) (hA : A ≠ 0) :
    ‖(C.frame A : V →L[ℝ] V)‖ ≤
      Real.sinh (Real.sqrt C.curv * ‖A‖) / (Real.sqrt C.curv * ‖A‖) := by
  have ha : 0 < Real.sqrt C.curv * ‖A‖ :=
    mul_pos (Real.sqrt_pos.2 C.curv_pos) (norm_pos_iff.2 hA)
  have hcont : Continuous fun t : ℝ => ((C.frame (t • A)).symm : V →L[ℝ] V) :=
    C.contDiff_frame_symm.continuous.comp (continuous_id.smul continuous_const)
  have h0 : (C.frame A : V →L[ℝ] V).comp ((C.frame ((0 : ℝ) • A)).symm : V →L[ℝ] V) =
      (C.frame A : V →L[ℝ] V) := by
    rw [zero_smul, C.frame_zero]
    ext v
    simp
  have h1 : Tendsto (fun t : ℝ =>
      ‖(C.frame A : V →L[ℝ] V).comp ((C.frame (t • A)).symm : V →L[ℝ] V)‖)
      (𝓝[>] 0) (𝓝 ‖(C.frame A : V →L[ℝ] V)‖) := by
    have hc2 : Continuous fun t : ℝ =>
        (C.frame A : V →L[ℝ] V).comp ((C.frame (t • A)).symm : V →L[ℝ] V) :=
      continuous_const.clm_comp hcont
    have := (hc2.norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  have hs : HasDerivAt (fun t : ℝ => Real.sinh (t * (Real.sqrt C.curv * ‖A‖)))
      (Real.cosh (0 * (Real.sqrt C.curv * ‖A‖)) * (Real.sqrt C.curv * ‖A‖)) 0 :=
    (Real.hasDerivAt_sinh _).comp 0 (hasDerivAt_mul_const _)
  have h2 : Tendsto (fun t : ℝ => Real.sinh (Real.sqrt C.curv * ‖A‖) /
      (t⁻¹ * Real.sinh (t * (Real.sqrt C.curv * ‖A‖))))
      (𝓝[>] 0) (𝓝 (Real.sinh (Real.sqrt C.curv * ‖A‖) / (Real.sqrt C.curv * ‖A‖))) := by
    have := hs.tendsto_slope_zero_right
    simp only [zero_mul, Real.cosh_zero, one_mul, zero_add, Real.sinh_zero, sub_zero,
      smul_eq_mul] at this
    exact tendsto_const_nhds.div this ha.ne'
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hb := C.norm_frame_smul_symm_le A t ht hA
  have hst : 0 < Real.sinh (t * (Real.sqrt C.curv * ‖A‖)) :=
    Real.sinh_pos_iff.2 (mul_pos ht.1 ha)
  have heq : Real.sqrt C.curv * (t * ‖A‖) = t * (Real.sqrt C.curv * ‖A‖) := by ring
  rw [heq] at hb
  refine hb.trans (le_of_eq ?_)
  field_simp

theorem abs_det_frame_le (A : V) (hA : A ≠ 0) :
    |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| ≤
      (Real.sinh (Real.sqrt C.curv * ‖A‖) / (Real.sqrt C.curv * ‖A‖)) ^
        (Module.finrank ℝ V - 1) := by
  have ha : 0 < Real.sqrt C.curv * ‖A‖ :=
    mul_pos (Real.sqrt_pos.2 C.curv_pos) (norm_pos_iff.2 hA)
  refine abs_det_le_of_map_eq (C.frame A : V →L[ℝ] V) (‖A‖⁻¹ • A) ?_ ?_
    (div_pos (Real.sinh_pos_iff.2 ha) ha) (C.norm_frame_le A hA)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hA)]
  · rw [ContinuousLinearEquiv.coe_coe, map_smul, C.frame_self]

theorem abs_det_frame_le_exp (A : V) :
    |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| ≤
      Real.exp ((Module.finrank ℝ V - 1 : ℕ) * (Real.sqrt C.curv * ‖A‖)) := by
  by_cases hA : A = 0
  · subst hA
    simp [C.frame_zero]
  · have ha : 0 < Real.sqrt C.curv * ‖A‖ :=
      mul_pos (Real.sqrt_pos.2 C.curv_pos) (norm_pos_iff.2 hA)
    calc _ ≤ _ := C.abs_det_frame_le A hA
      _ ≤ (Real.exp (Real.sqrt C.curv * ‖A‖)) ^ (Module.finrank ℝ V - 1) :=
          pow_le_pow_left₀ (div_pos (Real.sinh_pos_iff.2 ha) ha).le (sinh_div_le_exp ha) _
      _ = _ := by rw [← Real.exp_nat_mul]

theorem dens_pos (A : V) : 0 < |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| :=
  abs_pos.2 (LinearEquiv.isUnit_det' (C.frame A).toLinearEquiv).ne_zero

theorem isCompact_dist_le (y : V) (R : ℝ) : IsCompact {x | C.dist x y ≤ R} := by
  have hc : IsCompact ((fun z : V => C.sec y • z) '' Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).image (C.contDiff_smul _).continuous
  refine hc.of_isClosed_subset (isClosed_le (C.continuous_dist_left y) continuous_const) ?_
  intro x hx
  refine ⟨(C.sec y)⁻¹ • x, ?_, smul_inv_smul _ x⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← C.dist_eq_norm_inv_smul, C.dist_comm]
  exact hx

theorem bumpR_eq_zero (x y : V) (h : 2 ≤ C.dist x y ^ 2) : C.bumpR x y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem continuous_bumpR_left (y : V) : Continuous fun x => C.bumpR x y :=
  Real.smoothTransition.continuous.comp (continuous_const.sub ((C.continuous_dist_left y).pow 2))

theorem hasCompactSupport_bumpR (y : V) : HasCompactSupport fun x => C.bumpR x y :=
  HasCompactSupport.intro (C.isCompact_dist_le y 2) fun x hx => C.bumpR_eq_zero x y (by
    simp only [mem_ofPred_eq, not_le] at hx
    nlinarith)

end Chart

variable [MeasurableSpace V] [BorelSpace V]

namespace Chart

variable (C : Chart V Q)

theorem measurable_dens : Measurable fun A : V =>
    ENNReal.ofReal |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| :=
  C.continuous_absDet.measurable.ennreal_ofReal

theorem measurePreserving_smul (g : Q) : MeasurePreserving (fun A : V => g • A) C.vol C.vol := by
  have hm : ∀ h : Q, Measurable fun A : V => h • A :=
    fun h => (C.contDiff_smul h).continuous.measurable
  refine ⟨hm g, ?_⟩
  ext S hS
  have hpre : (fun A : V => g • A) ⁻¹' S = (fun A : V => g⁻¹ • A) '' S := by
    ext A
    simp only [mem_preimage, mem_image]
    constructor
    · intro hA
      exact ⟨g • A, hA, inv_smul_smul g A⟩
    · rintro ⟨B, hB, rfl⟩
      rwa [smul_inv_smul]
  rw [Measure.map_apply (hm g) hS, vol, withDensity_apply _ (hm g hS), withDensity_apply _ hS,
    hpre, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun A _ => (C.differentiable_act g⁻¹ A).hasFDerivAt.hasFDerivWithinAt)
      (MulAction.injective g⁻¹).injOn]
  refine setLIntegral_congr_fun hS fun A _ => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  exact congrArg ENNReal.ofReal (C.abs_det_frame_smul_mul g⁻¹ A)

noncomputable def smulMeasEquiv (g : Q) : V ≃ᵐ V where
  toFun A := g • A
  invFun A := g⁻¹ • A
  left_inv A := inv_smul_smul g A
  right_inv A := smul_inv_smul g A
  measurable_toFun := (C.contDiff_smul g).continuous.measurable
  measurable_invFun := (C.contDiff_smul g⁻¹).continuous.measurable

theorem integral_comp_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (y : V) : ∫ x, f (C.dist x y) ∂C.vol = ∫ x, f ‖x‖ ∂C.vol := by
  have h : ∀ x, C.dist x y = ‖(C.sec y)⁻¹ • x‖ := fun x => by
    rw [C.dist_comm, C.dist_eq_norm_inv_smul]
  simp_rw [h]
  exact MeasurePreserving.integral_comp' (f := C.smulMeasEquiv (C.sec y)⁻¹)
    (C.measurePreserving_smul (C.sec y)⁻¹) (fun x => f ‖x‖)

theorem lintegral_wt_lt_top {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) :
    ∫⁻ A, ENNReal.ofReal (wt s A ^ p.toReal) ∂C.vol < ∞ := by
  obtain ⟨hp1, hpt, hs, hκ⟩ := hz
  have hp : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hpt
  set m := Module.finrank ℝ V - 1 with hm
  set δ := s * p.toReal - m * Real.sqrt C.curv with hδdef
  have hδ : 0 < δ := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | h0
    · have : m = 0 := by rw [hm, h0]
      rw [hδdef, this]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      positivity
    · have : (m : ℝ) = (Module.finrank ℝ V : ℝ) - 1 := by
        rw [hm, Nat.cast_sub h0, Nat.cast_one]
      rw [hδdef, this]
      linarith
  have hwm : Measurable fun A : V => ENNReal.ofReal (wt s A ^ p.toReal) :=
    ((by unfold wt; fun_prop : Continuous fun A : V => wt s A).measurable.pow_const
      _).ennreal_ofReal
  rw [vol, lintegral_withDensity_eq_lintegral_mul _ C.measurable_dens hwm]
  refine lt_of_le_of_lt (lintegral_mono fun A => ?_) (integrable_exp_neg_norm hδ).lintegral_lt_top
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := C.abs_det_frame_le_exp A
  have h2 : wt s A ^ p.toReal = Real.exp (-(s * ‖A‖) * p.toReal) := by
    rw [wt, Real.exp_mul]
  rw [h2]
  calc |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| * Real.exp (-(s * ‖A‖) * p.toReal)
      ≤ Real.exp (m * (Real.sqrt C.curv * ‖A‖)) * Real.exp (-(s * ‖A‖) * p.toReal) := by
        gcongr
    _ = Real.exp (-(δ * ‖A‖)) := by
        rw [← Real.exp_add, hδdef]
        ring_nf

theorem vol_isLocallyFinite : IsLocallyFiniteMeasure C.vol :=
  IsLocallyFiniteMeasure.withDensity_ofReal C.continuous_absDet

theorem vol_isOpenPosMeasure : C.vol.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  rw [vol, withDensity_apply _ hU.measurableSet]
  apply ne_of_gt
  rw [lintegral_pos_iff_support C.measurable_dens]
  have hsupp : Function.support (fun A : V =>
      ENNReal.ofReal |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)|) = univ := by
    ext A
    simpa using abs_pos.1 (C.dens_pos A)
  rw [hsupp, Measure.restrict_apply_univ]
  exact hU.measure_pos volume hne

theorem bumpMass_pos : 0 < C.bumpMass := by
  have := C.vol_isOpenPosMeasure
  have := C.vol_isLocallyFinite
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (C.continuous_bumpR_left 0) (C.hasCompactSupport_bumpR 0)
    (fun x => Real.smoothTransition.nonneg _) ?_
  rw [bumpR, C.dist_self, Real.smoothTransition.one_of_one_le (by norm_num)]
  exact one_ne_zero

theorem contDiff_tauW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : V × V => C.tauW q.1 q.2 := by
  show ContDiff ℝ _ fun q : V × V => Real.smoothTransition (2 - C.dist q.1 q.2 ^ 2) / C.bumpMass
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub C.contDiff_dist_sq)).div_const _

theorem tauW_nonneg (x y : V) : 0 ≤ C.tauW x y :=
  div_nonneg (Real.smoothTransition.nonneg _) C.bumpMass_pos.le

theorem tauW_eq_zero (x y : V) (h : 2 ≤ C.dist x y ^ 2) : C.tauW x y = 0 := by
  rw [tauW, C.bumpR_eq_zero x y h, zero_div]

theorem integral_bumpR_left (y : V) : ∫ x, C.bumpR x y ∂C.vol = C.bumpMass := by
  have h1 := C.integral_comp_dist (fun r => Real.smoothTransition (2 - r ^ 2)) y
  have h2 := C.integral_comp_dist (fun r => Real.smoothTransition (2 - r ^ 2)) 0
  rw [bumpMass]
  unfold bumpR
  rw [h1, h2]

theorem integral_tauW_left (y : V) : ∫ x, C.tauW x y ∂C.vol = 1 := by
  simp only [tauW]
  rw [integral_div, C.integral_bumpR_left, div_self C.bumpMass_pos.ne']

theorem integral_tauW_right (x : V) : ∫ y, C.tauW x y ∂C.vol = 1 := by
  have h : ∀ y, C.tauW x y = C.tauW y x := fun y => by simp only [tauW, bumpR, C.dist_comm]
  simp_rw [h]
  exact C.integral_tauW_left x

theorem continuous_tauW_left (y : V) : Continuous fun x => C.tauW x y :=
  (C.continuous_bumpR_left y).div_const _

theorem integrable_tauW_left (y : V) : Integrable (fun x => C.tauW x y) C.vol := by
  have := C.vol_isLocallyFinite
  refine (C.continuous_tauW_left y).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (C.isCompact_dist_le y 2) fun x hx => C.tauW_eq_zero x y ?_)
  simp only [mem_ofPred_eq, not_le] at hx
  nlinarith

theorem differentiable_tauW (x : V) : Differentiable ℝ (C.tauW x) :=
  (C.contDiff_tauW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem hasFDerivAt_tauW (x y : V) : HasFDerivAt (C.tauW x) (C.dtau x y) y :=
  (C.differentiable_tauW x y).hasFDerivAt

theorem dtau_eq (x y : V) : C.dtau x y =
    (fderiv ℝ (fun q : V × V => C.tauW q.1 q.2) (x, y)).comp (ContinuousLinearMap.inr ℝ V V) := by
  have h1 : HasFDerivAt (fun q : V × V => C.tauW q.1 q.2)
      (fderiv ℝ (fun q : V × V => C.tauW q.1 q.2) (x, y)) (x, y) :=
    (C.contDiff_tauW.differentiable (by simp) _).hasFDerivAt
  exact (C.hasFDerivAt_tauW x y).unique (h1.comp y (hasFDerivAt_prodMk_right x y))

theorem continuous_dtau : Continuous fun q : V × V => C.dtau q.1 q.2 := by
  have h : (fun q : V × V => C.dtau q.1 q.2) = fun q =>
      (fderiv ℝ (fun q : V × V => C.tauW q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ V V) :=
    funext fun q => C.dtau_eq q.1 q.2
  rw [h]
  exact (C.contDiff_tauW.continuous_fderiv (by simp)).clm_comp continuous_const

theorem dtau_eq_zero_of_lt_dist (x y : V) (h : 2 < C.dist x y) : C.dtau x y = 0 := by
  have hev : C.tauW x =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (C.continuous_dist_right x)).mem_nhds h]
      with z hz
    have hz' : 2 < C.dist x z := hz
    exact C.tauW_eq_zero x z (by nlinarith)
  rw [dtau, hev.fderiv_eq, fderiv_const_apply]

theorem integral_dtau (y : V) : ∫ x, C.dtau x y ∂C.vol = 0 := by
  have := C.vol_isLocallyFinite
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ z ∈ Metric.ball y ε, C.dist y z < 1 := by
    have ht : Tendsto (fun z => C.dist y z) (𝓝 y) (𝓝 0) := by
      simpa [C.dist_self] using (C.continuous_dist_right y).tendsto y
    obtain ⟨ε, hε, h⟩ := Metric.tendsto_nhds_nhds.1 ht 1 one_pos
    refine ⟨ε, hε, fun z hz => ?_⟩
    have := h hz
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_abs_lt this
  set K := {x | C.dist x y ≤ 3} with hKdef
  have hK : IsCompact K := C.isCompact_dist_le y 3
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ K ×ˢ Metric.closedBall y ε, ‖C.dtau q.1 q.2‖ ≤ M :=
    (hK.prod (isCompact_closedBall y ε)).exists_bound_of_continuousOn
      C.continuous_dtau.continuousOn
  have hbound : ∀ᵐ x ∂C.vol, ∀ z ∈ Metric.ball y ε, ‖C.dtau x z‖ ≤ K.indicator (fun _ => M) x :=
    Eventually.of_forall fun x z hz => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hM (x, z) ⟨hx, Metric.ball_subset_closedBall hz⟩
      · rw [indicator_of_notMem hx, C.dtau_eq_zero_of_lt_dist x z ?_, norm_zero]
        rw [hKdef, mem_ofPred_eq, not_le] at hx
        have h1 := C.dist_triangle x z y
        have h2 := hεd z hz
        rw [C.dist_comm z y] at h1
        linarith
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := C.vol)
    (F := fun z x => C.tauW x z) (F' := fun z x => C.dtau x z) (x₀ := y)
    (bound := K.indicator fun _ => M) (Metric.ball_mem_nhds y hε)
    (Eventually.of_forall fun z => (C.continuous_tauW_left z).aestronglyMeasurable)
    (C.integrable_tauW_left y)
    ((C.continuous_dtau.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    hbound
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (Eventually.of_forall fun x z _ => C.hasFDerivAt_tauW x z)
  have hconst : HasFDerivAt (fun z => ∫ x, C.tauW x z ∂C.vol) (0 : V →L[ℝ] ℝ) y := by
    simp_rw [C.integral_tauW_left]
    exact hasFDerivAt_const 1 y
  exact hderiv.unique hconst

end Chart

end Bost.Lafforgue

module

public import Bost.Lafforgue.Poincare.EquivariantFarTail
public import Bost.Lafforgue.Poincare.Radial

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def eqfN_Psi (j : ℕ) (v : Lam V) : Alt V j :=
  if hj : j < Module.finrank ℝ V + 1 then (toFib V j).symm (WithLp.ofLp v ⟨j, hj⟩) else 0

theorem eqfN_Psi_sub (j : ℕ) (v w : Lam V) :
    eqfN_Psi j v - eqfN_Psi j w = eqfN_Psi j (v - w) := by
  unfold eqfN_Psi
  split_ifs with hj
  · rw [WithLp.ofLp_sub, Pi.sub_apply, map_sub]
  · exact sub_zero 0

theorem eqfN_Psi_bound (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Lam V, ‖eqfN_Psi j v‖ ≤ c * ‖v‖ := by
  by_cases hj : j < Module.finrank ℝ V + 1
  · obtain ⟨c, hc0, hc⟩ := exists_toFib_symm_bound (V := V) j
    refine ⟨c, hc0, fun v => ?_⟩
    simp only [eqfN_Psi, hj, ↓reduceDIte]
    exact (hc _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hc0)
  · refine ⟨0, le_rfl, fun v => ?_⟩
    simp [eqfN_Psi, hj]

theorem eqfN_enorm_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  rw [sub_eq_add_neg]
  exact (enorm_add_le _ _).trans_eq (by rw [enorm_neg])

omit [FiniteDimensional ℝ V] in
theorem eqfN_norm_H_le {k : ℕ} (A : Alt V (k + 1)) (a : V) (L : V →L[ℝ] V) (hL : ‖L‖ ≤ 1) :
    ‖(A.curryLeft a).compContinuousLinearMap L‖ ≤ ‖A‖ * ‖a‖ := by
  calc _ ≤ ‖A.curryLeft a‖ * ‖L‖ ^ Fintype.card (Fin k) :=
        ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (‖A‖ * ‖a‖) * 1 := by
        gcongr
        · exact (A.curryLeft.le_opNorm _).trans_eq
            (by rw [ContinuousAlternatingMap.norm_curryLeft])
        · exact pow_le_one₀ (norm_nonneg _) hL
    _ = ‖A‖ * ‖a‖ := mul_one _

omit [FiniteDimensional ℝ V] in
theorem eqfN_comp_sub_le {k : ℕ} (G : Alt V k) (L M : V →L[ℝ] V) (hL : ‖L‖ ≤ 1)
    (hM : ‖M‖ ≤ 1) :
    ‖G.compContinuousLinearMap L - G.compContinuousLinearMap M‖ ≤ ‖G‖ * k * ‖L - M‖ := by
  classical
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (G.norm_image_sub_le' _ _).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg G)
  have hterm : ∀ i : Fin k, (∏ j, if j = i then ‖(L ∘ m) i - (M ∘ m) i‖
      else max ‖(L ∘ m) j‖ ‖(M ∘ m) j‖) ≤ ‖L - M‖ * ∏ j, ‖m j‖ := by
    intro i
    calc (∏ j, if j = i then ‖(L ∘ m) i - (M ∘ m) i‖ else max ‖(L ∘ m) j‖ ‖(M ∘ m) j‖)
        ≤ ∏ j, ((if j = i then ‖L - M‖ else 1) * ‖m j‖) := by
          refine Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) fun j _ => ?_
          split_ifs with h
          · subst h
            simp only [Function.comp_apply]
            rw [← sub_apply]
            exact (L - M).le_opNorm _
          · rw [one_mul]
            simp only [Function.comp_apply]
            refine max_le ((L.le_opNorm _).trans ?_) ((M.le_opNorm _).trans ?_)
            · exact mul_le_of_le_one_left (norm_nonneg _) hL
            · exact mul_le_of_le_one_left (norm_nonneg _) hM
      _ = ‖L - M‖ * ∏ j, ‖m j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i,
            ite_eq_left (Finset.mem_univ i)]
  calc _ ≤ ∑ _i : Fin k, ‖L - M‖ * ∏ j, ‖m j‖ := Finset.sum_le_sum fun i _ => hterm i
    _ = k * (‖L - M‖ * ∏ j, ‖m j‖) := by simp
    _ = _ := by ring

omit [FiniteDimensional ℝ V] in
theorem eqfN_H_sub_le {k : ℕ} (A B : Alt V (k + 1)) (a b : V) (L M : V →L[ℝ] V)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) :
    ‖(A.curryLeft a).compContinuousLinearMap L - (B.curryLeft b).compContinuousLinearMap M‖ ≤
      ‖A - B‖ + ‖B‖ * (‖a - b‖ + k * ‖L - M‖) := by
  have e : (A.curryLeft a).compContinuousLinearMap L - (B.curryLeft b).compContinuousLinearMap M =
      ((A - B).curryLeft a).compContinuousLinearMap L +
        (B.curryLeft (a - b)).compContinuousLinearMap L +
          ((B.curryLeft b).compContinuousLinearMap L - (B.curryLeft b).compContinuousLinearMap M) := by
    ext m
    simp
  rw [e]
  have h1 := eqfN_norm_H_le (A - B) a L hL
  have h2 := eqfN_norm_H_le B (a - b) L hL
  have h3 := eqfN_comp_sub_le (B.curryLeft b) L M hL hM
  have h4 : ‖B.curryLeft b‖ ≤ ‖B‖ :=
    (B.curryLeft.le_opNorm b).trans (by
      rw [ContinuousAlternatingMap.norm_curryLeft]
      exact mul_le_of_le_one_right (norm_nonneg _) hb)
  have h5 : ‖A - B‖ * ‖a‖ ≤ ‖A - B‖ := mul_le_of_le_one_right (norm_nonneg _) ha
  have h6 : ‖B.curryLeft b‖ * k * ‖L - M‖ ≤ ‖B‖ * k * ‖L - M‖ := by gcongr
  refine (norm_add₃_le).trans ?_
  nlinarith [norm_nonneg B]

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_dist_nonneg (x y : V) : 0 ≤ C.dist x y := by
  have h := C.dist_triangle x y x
  rw [C.dist_self, C.dist_comm y x] at h
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_geod_zero (u x : V) : C.geod u 0 x = u := by
  have h := C.smul_geod (C.sec u) 0 0 ((C.sec u)⁻¹ • x)
  rw [C.geod_zero_left, zero_smul, C.sec_smul_zero, smul_inv_smul] at h
  exact h.symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_unfrm (Y : V → Lam V) (j : ℕ) (B : V) :
    C.unfrm Y j B = (eqfN_Psi j (Y B)).compContinuousLinearMap (C.frame B : V →L[ℝ] V) := by
  by_cases hj : j < Module.finrank ℝ V + 1
  · rw [C.unfrm_apply_of_lt Y hj]
    simp only [eqfN_Psi, hj, ↓reduceDIte]
  · rw [C.unfrm_apply_of_not_lt Y hj]
    simp only [eqfN_Psi, hj, ↓reduceDIte, zero_comp_alt]

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_deriv_symm (c x : V) (t : ℝ) :
    fderiv ℝ (fun s => C.geod c s x) t 1 = -(fderiv ℝ (fun σ => C.geod x σ c) (1 - t) 1) := by
  have hg : Differentiable ℝ fun σ : ℝ => C.geod x σ c :=
    (C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp)
  have e : (fun s => C.geod c s x) = fun s => C.geod x (1 - s) c :=
    funext fun s => C.geod_symm c s x
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h : HasDerivAt (fun s => C.geod x (1 - s) c)
      ((-1 : ℝ) • deriv (fun σ => C.geod x σ c) (1 - t)) t :=
    (hg (1 - t)).hasDerivAt.scomp t h1
  rw [e, fderiv_apply_one_eq_deriv, h.deriv, fderiv_apply_one_eq_deriv]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_continuous_fderiv_t (c x : V) :
    Continuous fun t : ℝ => fderiv ℝ (fun s => C.geod c s x) t := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun s : ℝ => C.geod c s x :=
    C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  exact h.continuous_fderiv (by simp)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_continuous_fderiv_x (c x : V) :
    Continuous fun t : ℝ => fderiv ℝ (fun y => C.geod c t y) x := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (t : ℝ) (y : V) => C.geod c t y) :=
    C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  exact (h.fderiv (n := 0) contDiff_const (by simp)).continuous

noncomputable def eqfN_I (Y : V → Lam V) (k : ℕ) (c x : V) (t : ℝ) : Alt V k :=
  (((C.unfrm Y (k + 1) (C.geod c t x)).curryLeft
      (fderiv ℝ (fun s => C.geod c s x) t 1)).compContinuousLinearMap
        (fderiv ℝ (fun y => C.geod c t y) x)).compContinuousLinearMap
    ((C.frame x).symm : V →L[ℝ] V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_continuous_G {Y : V → Lam V} (hY : Continuous Y) (k : ℕ) (c x : V) :
    Continuous fun t : ℝ => ((C.unfrm Y (k + 1) (C.geod c t x)).curryLeft
      (fderiv ℝ (fun s => C.geod c s x) t 1)).compContinuousLinearMap
        (fderiv ℝ (fun y => C.geod c t y) x) := by
  have hg : Continuous fun t : ℝ => C.geod c t x :=
    C.contDiff_geod.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have h1 : Continuous fun t : ℝ => (C.unfrm Y (k + 1) (C.geod c t x)).curryLeft :=
    ContinuousAlternatingMap.curryLeftLI.continuous.comp ((C.continuous_unfrm hY (k + 1)).comp hg)
  have h2 : Continuous fun t : ℝ => (C.unfrm Y (k + 1) (C.geod c t x)).curryLeft
      (fderiv ℝ (fun s => C.geod c s x) t 1) :=
    h1.clm_apply ((C.eqfN_continuous_fderiv_t c x).clm_apply continuous_const)
  have h3 : Continuous fun t : ℝ => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (fun y => C.geod c t y) x) : Alt V k →L[ℝ] Alt V k) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      (C.eqfN_continuous_fderiv_x c x)
  exact h3.clm_apply h2

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_continuous_I {Y : V → Lam V} (hY : Continuous Y) (k : ℕ) (c x : V) :
    Continuous (C.eqfN_I Y k c x) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM ((C.frame x).symm : V →L[ℝ] V) :
    Alt V k →L[ℝ] Alt V k).continuous.comp (C.eqfN_continuous_G hY k c x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_I_eq (Y : V → Lam V) (k : ℕ) (c x : V) (t : ℝ) :
    C.eqfN_I Y k c x t =
      ((eqfN_Psi (k + 1) (Y (C.geod c t x))).curryLeft
          ((C.frame (C.geod c t x) : V →L[ℝ] V)
            (fderiv ℝ (fun s => C.geod c s x) t 1))).compContinuousLinearMap
        ((C.frame (C.geod c t x) : V →L[ℝ] V).comp
          ((fderiv ℝ (fun y => C.geod c t y) x).comp ((C.frame x).symm : V →L[ℝ] V))) := by
  rw [eqfN_I, C.eqfN_unfrm, ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    comp_comp_alt, comp_comp_alt]

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_I_norm_le (Y : V → Lam V) (k : ℕ) (c x : V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    {c2 : ℝ} (_hc20 : 0 ≤ c2) (hc2 : ∀ v : Lam V, ‖eqfN_Psi (k + 1) v‖ ≤ c2 * ‖v‖) :
    ‖C.eqfN_I Y k c x t‖ ≤ c2 * C.dist c x * ‖Y (C.geod c t x)‖ := by
  rw [C.eqfN_I_eq]
  have hL := (C.norm_frame_fderiv_geod_le c x t ht).trans ht.2
  have hn : ‖(C.frame (C.geod c t x) : V →L[ℝ] V) (fderiv ℝ (fun s => C.geod c s x) t 1)‖ =
      C.dist c x := C.norm_frame_deriv_geod c x t
  refine (eqfN_norm_H_le _ _ _ hL).trans ?_
  rw [hn]
  calc ‖eqfN_Psi (k + 1) (Y (C.geod c t x))‖ * C.dist c x ≤
        (c2 * ‖Y (C.geod c t x)‖) * C.dist c x :=
        mul_le_mul_of_nonneg_right (hc2 _) (C.eqfN_dist_nonneg c x)
    _ = c2 * C.dist c x * ‖Y (C.geod c t x)‖ := by ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_split {Y : V → Lam V} (hY : Continuous Y) (k : ℕ) (c x : V) {R : ℝ}
    (hd : R < C.dist c x) (hR : 0 ≤ R) :
    (C.radialAt c (C.unfrm Y) k x).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V) =
      (∫ t in (0 : ℝ)..(1 - R / C.dist c x), C.eqfN_I Y k c x t) +
        ∫ r in (0 : ℝ)..R, (C.dist c x)⁻¹ • C.eqfN_I Y k c x (1 - r / C.dist c x) := by
  have hI := C.eqfN_continuous_I hY k c x
  have hd0 : C.dist c x ≠ 0 := (lt_of_le_of_lt hR hd).ne'
  set Λ : Alt V k →L[ℝ] Alt V k :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM ((C.frame x).symm : V →L[ℝ] V)
  have h1 : (C.radialAt c (C.unfrm Y) k x).compContinuousLinearMap
      ((C.frame x).symm : V →L[ℝ] V) = ∫ t in (0 : ℝ)..1, C.eqfN_I Y k c x t :=
    (Λ.intervalIntegral_comp_comm ((C.eqfN_continuous_G hY k c x).intervalIntegrable 0 1)).symm
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hI.intervalIntegrable 0 _)
    (hI.intervalIntegrable _ 1)]
  congr 1
  rw [intervalIntegral.integral_smul]
  have e1 := intervalIntegral.inv_smul_integral_comp_div
    (fun s => C.eqfN_I Y k c x (1 - s)) (a := 0) (b := R) (C.dist c x)
  rw [e1, intervalIntegral.integral_comp_sub_left (C.eqfN_I Y k c x) 1]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_tail_le {Y : V → Lam V} (k : ℕ) (c x : V) {R : ℝ} (hR : 0 ≤ R)
    (hd : R < C.dist c x) {c2 : ℝ} (hc20 : 0 ≤ c2)
    (hc2 : ∀ v : Lam V, ‖eqfN_Psi (k + 1) v‖ ≤ c2 * ‖v‖) :
    ‖∫ t in (0 : ℝ)..(1 - R / C.dist c x), C.eqfN_I Y k c x t‖ₑ ≤
      ENNReal.ofReal c2 * C.tailR c R Y x := by
  have hdp : 0 < C.dist c x := lt_of_le_of_lt hR hd
  have hRd : R / C.dist c x ≤ 1 := (div_le_one hdp).2 hd.le
  have hRd0 : 0 ≤ R / C.dist c x := div_nonneg hR hdp.le
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ t in Ioc 0 (1 - R / C.dist c x), ‖C.eqfN_I Y k c x t‖ₑ ≤
        ∫⁻ t in Ioc 0 (1 - R / C.dist c x), ENNReal.ofReal c2 *
          (ENNReal.ofReal (C.dist c x) * ‖Y (C.geod c t x)‖ₑ) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
        have h := C.eqfN_I_norm_le Y k c x t ht' hc20 hc2
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (C.eqfN_dist_nonneg c x),
          ← ENNReal.ofReal_mul hc20]
        exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))
    _ = ENNReal.ofReal c2 * (ENNReal.ofReal (C.dist c x) *
          ∫⁻ t in Ioc 0 (1 - R / C.dist c x), ‖Y (C.geod c t x)‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c2 * C.tailR c R Y x := by
        refine mul_le_mul_right (mul_le_mul_right (lintegral_mono_set fun t ht => ?_) _) _
        refine ⟨⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        have h2 : R / C.dist c x ≤ 1 - t := by linarith [ht.2]
        exact (div_le_iff₀ hdp).1 h2

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_comp_bound {Y : V → Lam V} (hY : Continuous Y) (k : ℕ) (u x : V) {R B : ℝ}
    (hR : 0 ≤ R) (hdu : R < C.dist u x) (hd0 : R < C.dist 0 x) {c2 : ℝ} (hc20 : 0 ≤ c2)
    (hc2 : ∀ v : Lam V, ‖eqfN_Psi (k + 1) v‖ ≤ c2 * ‖v‖)
    (hB : ∀ r ∈ Icc (0 : ℝ) R, ‖(C.dist u x)⁻¹ • C.eqfN_I Y k u x (1 - r / C.dist u x) -
      (C.dist 0 x)⁻¹ • C.eqfN_I Y k 0 x (1 - r / C.dist 0 x)‖ ≤ B) :
    ‖(C.radialAt u (C.unfrm Y) k x).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V) -
        (C.radialAt 0 (C.unfrm Y) k x).compContinuousLinearMap
          ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤
      ENNReal.ofReal (B * R) + ENNReal.ofReal c2 * (C.tailR u R Y x + C.tailR 0 R Y x) := by
  rw [C.eqfN_split hY k u x hdu hR, C.eqfN_split hY k 0 x hd0 hR]
  have hint : ∀ c : V, IntervalIntegrable
      (fun r => (C.dist c x)⁻¹ • C.eqfN_I Y k c x (1 - r / C.dist c x)) volume 0 R := by
    intro c
    exact ((continuous_const : Continuous fun _ : ℝ => (C.dist c x)⁻¹).smul
      ((C.eqfN_continuous_I hY k c x).comp (show Continuous fun r : ℝ => 1 - r / C.dist c x by fun_prop))).intervalIntegrable 0 R
  set Tu := ∫ t in (0 : ℝ)..(1 - R / C.dist u x), C.eqfN_I Y k u x t
  set T0 := ∫ t in (0 : ℝ)..(1 - R / C.dist 0 x), C.eqfN_I Y k 0 x t
  set Nu := ∫ r in (0 : ℝ)..R, (C.dist u x)⁻¹ • C.eqfN_I Y k u x (1 - r / C.dist u x) with hNu
  set N0 := ∫ r in (0 : ℝ)..R, (C.dist 0 x)⁻¹ • C.eqfN_I Y k 0 x (1 - r / C.dist 0 x) with hN0
  have hN : ‖Nu - N0‖ₑ ≤ ENNReal.ofReal (B * R) := by
    rw [hNu, hN0, ← intervalIntegral.integral_sub (hint u) (hint 0), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hR])
    rw [Set.uIoc_of_le hR] at hr
    exact hB r ⟨hr.1.le, hr.2⟩
  have e : Tu + Nu - (T0 + N0) = Tu - T0 + (Nu - N0) := by abel
  rw [e]
  calc ‖Tu - T0 + (Nu - N0)‖ₑ ≤ ‖Tu - T0‖ₑ + ‖Nu - N0‖ₑ := enorm_add_le (Tu - T0) (Nu - N0)
    _ ≤ (‖Tu‖ₑ + ‖T0‖ₑ) + ENNReal.ofReal (B * R) := add_le_add (eqfN_enorm_sub_le _ _) hN
    _ ≤ (ENNReal.ofReal c2 * C.tailR u R Y x + ENNReal.ofReal c2 * C.tailR 0 R Y x) +
          ENNReal.ofReal (B * R) :=
        add_le_add (add_le_add (C.eqfN_tail_le k u x hR hdu hc20 hc2)
          (C.eqfN_tail_le k 0 x hR hd0 hc20 hc2)) le_rfl
    _ = _ := by ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_near_eq (Y : V → Lam V) (k : ℕ) (c x : V) (r : ℝ) :
    (C.dist c x)⁻¹ • C.eqfN_I Y k c x (1 - r / C.dist c x) =
      ((eqfN_Psi (k + 1) (Y (C.geod x (r / C.dist c x) c))).curryLeft
        (-((C.dist c x)⁻¹ • (C.frame (C.geod x (r / C.dist c x) c) : V →L[ℝ] V)
          (fderiv ℝ (fun t => C.geod x t c) (r / C.dist c x) 1)))).compContinuousLinearMap
        ((C.frame (C.geod x (r / C.dist c x) c) : V →L[ℝ] V).comp
          ((fderiv ℝ (fun y => C.geod c (1 - r / C.dist c x) y) x).comp
            ((C.frame x).symm : V →L[ℝ] V))) := by
  have hg : C.geod c (1 - r / C.dist c x) x = C.geod x (r / C.dist c x) c := by
    rw [C.geod_symm, sub_sub_cancel]
  rw [C.eqfN_I_eq, hg, C.eqfN_deriv_symm, sub_sub_cancel]
  ext m
  simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_norm_a_le (c x : V) (r : ℝ) (hd : C.dist c x ≠ 0) :
    ‖-((C.dist c x)⁻¹ • (C.frame (C.geod x (r / C.dist c x) c) : V →L[ℝ] V)
      (fderiv ℝ (fun t => C.geod x t c) (r / C.dist c x) 1))‖ ≤ 1 := by
  have h : ‖(C.frame (C.geod x (r / C.dist c x) c) : V →L[ℝ] V)
      (fderiv ℝ (fun t => C.geod x t c) (r / C.dist c x) 1)‖ = C.dist x c :=
    C.norm_frame_deriv_geod x c _
  rw [norm_neg, norm_smul, h, C.dist_comm x c, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (C.eqfN_dist_nonneg c x), inv_mul_cancel₀ hd]

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_norm_L_le (c x : V) (r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ C.dist c x) :
    ‖(C.frame (C.geod x (r / C.dist c x) c) : V →L[ℝ] V).comp
      ((fderiv ℝ (fun y => C.geod c (1 - r / C.dist c x) y) x).comp
        ((C.frame x).symm : V →L[ℝ] V))‖ ≤ 1 := by
  have h01 : r / C.dist c x ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr (C.eqfN_dist_nonneg c x), div_le_one_of_le₀ hrd (C.eqfN_dist_nonneg c x)⟩
  have ht : 1 - r / C.dist c x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h01.2], by linarith [h01.1]⟩
  have h := C.norm_frame_fderiv_geod_le c x _ ht
  rw [C.geod_symm c (1 - r / C.dist c x) x, sub_sub_cancel] at h
  exact h.trans ht.2

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_dist_x_gamma (x : V) (r : ℝ) (hr : 0 ≤ r) (hrx : r ≤ ‖x‖) (hx : 0 < ‖x‖) :
    C.dist x (C.geod x (r / ‖x‖) 0) = r := by
  have h := C.dist_geod x 0 0 (r / ‖x‖) ⟨le_rfl, zero_le_one⟩
    ⟨div_nonneg hr hx.le, (div_le_one hx).2 hrx⟩
  rw [C.eqfN_geod_zero, C.dist_comm x 0, C.dist_zero_left, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg hr hx.le), div_mul_cancel₀ _ hx.ne'] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfN_dist_gamma (u x : V) (r : ℝ) (hr : 0 ≤ r) (hru : r ≤ C.dist u x) (hrx : r ≤ ‖x‖)
    (hx : 0 < ‖x‖) (hdu : 0 < C.dist u x) :
    C.dist (C.geod x (r / ‖x‖) 0) (C.geod x (r / C.dist u x) u) ≤
      2 * r * ‖u‖ / C.dist u x := by
  have hs0 : r / ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr hx.le, (div_le_one hx).2 hrx⟩
  have hsu : r / C.dist u x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr hdu.le, (div_le_one hdu).2 hru⟩
  have h1 := C.dist_geod x 0 (r / ‖x‖) (r / C.dist u x) hs0 hsu
  have h2 := C.dist_geod_geod_le x 0 u (r / C.dist u x) hsu
  have h3 := C.dist_triangle (C.geod x (r / ‖x‖) 0) (C.geod x (r / C.dist u x) 0)
    (C.geod x (r / C.dist u x) u)
  rw [C.dist_comm x 0, C.dist_zero_left] at h1
  rw [C.dist_zero_left] at h2
  have hab : |C.dist u x - ‖x‖| ≤ ‖u‖ := by
    have t1 := C.dist_triangle u 0 x
    have t2 := C.dist_triangle 0 u x
    rw [C.dist_comm u 0, C.dist_zero_left, C.dist_zero_left] at t1
    rw [C.dist_zero_left, C.dist_zero_left] at t2
    rw [abs_le]
    constructor <;> linarith
  have e : |r / ‖x‖ - r / C.dist u x| * ‖x‖ = r * |C.dist u x - ‖x‖| / C.dist u x := by
    have e0 : (r / ‖x‖ - r / C.dist u x) * ‖x‖ = r * (C.dist u x - ‖x‖) / C.dist u x := by
      field_simp
    rw [← abs_of_pos hx, ← abs_mul, abs_of_pos hx, e0, abs_div, abs_mul, abs_of_nonneg hr,
      abs_of_pos hdu]
  have h4 : r * |C.dist u x - ‖x‖| / C.dist u x ≤ r * ‖u‖ / C.dist u x :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hr) hdu.le
  have h5 : r / C.dist u x * ‖u‖ = r * ‖u‖ / C.dist u x := by ring
  have h6 : 2 * r * ‖u‖ / C.dist u x = r * ‖u‖ / C.dist u x + r * ‖u‖ / C.dist u x := by ring
  rw [h6]
  linarith

private theorem radial_lipschitz_bound {c L M η J n K : ℝ}
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hJ : 0 ≤ J) (hK : L+M*(n+1) ≤ K) :
    c*(L*η*J)+c*(M*J)*(η*(n+1)) ≤ c*η*K*J := by
  calc
    _ = c*η*J*(L+M*(n+1)) := by ring
    _ ≤ c*η*J*K := mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg hc hη) hJ)
    _ = _ := by ring

theorem near_pointwise : ∃ c : ℝ, 0 ≤ c ∧ ∀ R ρ₀ : ℝ, 0 ≤ R → ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ,
    ∀ f : V → Lam V, LocallyIntegrable f C.vol → ∀ u x : V, ‖u‖ ≤ ρ₀ → N ≤ ‖x‖ →
      ‖C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) x - C.Iraw (C.Eraw f) x‖ₑ ≤
        ENNReal.ofReal ε * ∫⁻ w in {w | C.dist x w ≤ r}, ‖f w‖ₑ ∂C.vol +
          ENNReal.ofReal c * (C.tailR u R (C.Eraw f) x + C.tailR 0 R (C.Eraw f) x) := by
  choose c1 hc10 hc1 using fun k : ℕ => exists_toFib_bound (V := V) k
  choose c2 hc20 hc2 using fun j : ℕ => eqfN_Psi_bound (V := V) j
  set n := Module.finrank ℝ V with hn
  set Ct : ℝ := ∑ k : Fin (n + 1), c1 k * c2 ((k : ℕ) + 1) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun k _ => mul_nonneg (hc10 _) (hc20 _)
  refine ⟨Ct, hCt0, fun R ρ₀ hR => ?_⟩
  obtain ⟨cl, rl, hl⟩ := C.Eraw_lipschitz
  obtain ⟨cc, rc, hc⟩ := C.Eraw_local
  refine ⟨R + |rl| + |rc|, fun ε hε => ?_⟩
  set K0 : ℝ := |cl| + |cc| * (n + 2) + 1 with hK0
  have hK0p : 0 < K0 := by positivity
  set η : ℝ := ε / ((R + 1) * (Ct + 1) * K0) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨Nr, hNr⟩ := C.radial_close R ρ₀ η hη
  obtain ⟨Nj, hNj⟩ := C.jacobi_close R ρ₀ η hη
  set δ : ℝ := min 1 η with hδ_def
  have hδ : 0 < δ := lt_min one_pos hη
  refine ⟨max (max Nr Nj) (|ρ₀| + R + 1 + 2 * R * |ρ₀| / δ), ?_⟩
  intro f hf u x hu hx
  have hxr : Nr ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxj : Nj ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxb : |ρ₀| + R + 1 + 2 * R * |ρ₀| / δ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hu' : ‖u‖ ≤ |ρ₀| := hu.trans (le_abs_self _)
  have hfrac : 0 ≤ 2 * R * |ρ₀| / δ := by positivity
  have hd0 : C.dist 0 x = ‖x‖ := C.dist_zero_left x
  have hdu_ge : ‖x‖ - ‖u‖ ≤ C.dist u x := by
    have := C.dist_triangle 0 u x
    rw [C.dist_zero_left, C.dist_zero_left] at this
    linarith
  have hduR : R + 1 + 2 * R * |ρ₀| / δ ≤ C.dist u x := by linarith
  have hdu : R < C.dist u x := by linarith
  have hdup : 0 < C.dist u x := by linarith
  have hxR : R < ‖x‖ := by linarith [abs_nonneg ρ₀]
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : R < C.dist 0 x := by rw [hd0]; exact hxR
  have hYc : Continuous (C.Eraw f) := C.continuous_Eraw hf
  set ρ : ℝ := R + |rl| + |rc| with hρ
  set S : Set V := {w | C.dist x w ≤ ρ} with hS
  have hSc : IsCompact S := by
    have e : S = {w | C.dist w x ≤ ρ} := by
      ext w
      simp only [hS, Set.mem_ofPred_eq, C.dist_comm x w]
    rw [e]
    exact C.isCompact_dist_le x ρ
  have hfS : IntegrableOn (fun w => ‖f w‖) S C.vol := (hf.integrableOn_isCompact hSc).norm
  set J : ℝ := ∫ w in S, ‖f w‖ ∂C.vol with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hJle : ENNReal.ofReal J ≤ ∫⁻ w in S, ‖f w‖ₑ ∂C.vol := by
    rw [hJ, integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable.restrict]
    exact ENNReal.ofReal_toReal_le
  have hball : ∀ r ∈ Icc (0 : ℝ) R, ∀ ρ' : ℝ, ρ' ≤ |rl| + |rc| →
      ∫ w in {w | C.dist (C.geod x (r / ‖x‖) 0) w ≤ ρ'}, ‖f w‖ ∂C.vol ≤ J := by
    intro r hr ρ' hρ'
    refine setIntegral_mono_set hfS (ae_of_all _ fun _ => norm_nonneg _) ?_
    refine ae_of_all _ fun w hw => ?_
    have hw' : C.dist (C.geod x (r / ‖x‖) 0) w ≤ ρ' := hw
    have h1 := C.dist_triangle x (C.geod x (r / ‖x‖) 0) w
    rw [C.eqfN_dist_x_gamma x r hr.1 (hr.2.trans hxR.le) hxp] at h1
    show C.dist x w ≤ ρ
    linarith [hr.2]
  have hk : ∀ k : Fin (n + 1),
      ‖WithLp.ofLp (C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) x - C.Iraw (C.Eraw f) x) k‖ₑ ≤
        ENNReal.ofReal (c1 k) * (ENNReal.ofReal ((c2 ((k : ℕ) + 1) * η * K0 * J) * R) +
          ENNReal.ofReal (c2 ((k : ℕ) + 1)) *
            (C.tailR u R (C.Eraw f) x + C.tailR 0 R (C.Eraw f) x)) := by
    intro k
    have e : WithLp.ofLp (C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) x - C.Iraw (C.Eraw f) x) k =
        toFib V k ((C.radialAt u (C.unfrm (C.Eraw f)) k x).compContinuousLinearMap
            ((C.frame x).symm : V →L[ℝ] V) -
          (C.radialAt 0 (C.unfrm (C.Eraw f)) k x).compContinuousLinearMap
            ((C.frame x).symm : V →L[ℝ] V)) := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, map_sub]
      rfl
    rw [e]
    refine (enorm_le_ofReal_mul (hc10 k) (hc1 k _)).trans ?_
    refine mul_le_mul_right (C.eqfN_comp_bound hYc k u x hR hdu hx0 (hc20 _) (hc2 _) ?_) _
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hru : r ≤ C.dist u x := hr.2.trans hdu.le
    have hrx : r ≤ ‖x‖ := hr.2.trans hxR.le
    rw [C.eqfN_near_eq, C.eqfN_near_eq]
    have ha := C.eqfN_norm_a_le u x r hdup.ne'
    have hb := C.eqfN_norm_a_le 0 x r (by rw [hd0]; exact hxp.ne')
    have hL := C.eqfN_norm_L_le u x r hr0 hru
    have hM := C.eqfN_norm_L_le 0 x r hr0 (by rw [hd0]; exact hrx)
    rw [hd0] at hb hM ⊢
    refine (eqfN_H_sub_le _ _ _ _ _ _ ha hb hL hM).trans ?_
    have hrad := hNr x u r hxr hu hr
    have hjac := hNj x u r hxj hu hr
    have hav : ‖-((C.dist u x)⁻¹ • (C.frame (C.geod x (r / C.dist u x) u) : V →L[ℝ] V)
          (fderiv ℝ (fun t => C.geod x t u) (r / C.dist u x) 1)) -
        -(‖x‖⁻¹ • (C.frame (C.geod x (r / ‖x‖) 0) : V →L[ℝ] V)
          (fderiv ℝ (fun t => C.geod x t 0) (r / ‖x‖) 1))‖ ≤ η := by
      rw [neg_sub_neg, norm_sub_rev]
      exact hrad
    set γ0 := C.geod x (r / ‖x‖) 0 with hγ0
    set γu := C.geod x (r / C.dist u x) u with hγu
    have hdist : C.dist γ0 γu ≤ δ := by
      refine (C.eqfN_dist_gamma u x r hr0 hru hrx hxp hdup).trans ?_
      rw [div_le_iff₀ hdup]
      have h1 : 2 * r * ‖u‖ ≤ 2 * R * |ρ₀| := by
        have := mul_le_mul hr.2 hu' (norm_nonneg u) hR
        nlinarith
      have h2 : 2 * R * |ρ₀| ≤ δ * C.dist u x := by
        have := (div_le_iff₀ hδ).1 (show 2 * R * |ρ₀| / δ ≤ C.dist u x by linarith)
        linarith
      linarith
    have hdist1 : C.dist γ0 γu ≤ 1 := hdist.trans (min_le_left _ _)
    have hdistη : C.dist γ0 γu ≤ η := hdist.trans (min_le_right _ _)
    have hAB : ‖eqfN_Psi ((k : ℕ) + 1) (C.Eraw f γu) - eqfN_Psi ((k : ℕ) + 1) (C.Eraw f γ0)‖ ≤
        c2 ((k : ℕ) + 1) * (|cl| * η * J) := by
      rw [eqfN_Psi_sub]
      refine (hc2 _ _).trans (mul_le_mul_of_nonneg_left ?_ (hc20 _))
      rw [norm_sub_rev]
      have hlip := hl f hf γ0 γu hdist1
      have hI0 : 0 ≤ ∫ w in {w | C.dist γ0 w ≤ rl}, ‖f w‖ ∂C.vol :=
        integral_nonneg fun _ => norm_nonneg _
      have hIJ := hball r hr rl (by linarith [le_abs_self rl, abs_nonneg rc])
      have hD0 := C.eqfN_dist_nonneg γ0 γu
      calc ‖C.Eraw f γ0 - C.Eraw f γu‖ ≤ cl * C.dist γ0 γu *
            ∫ w in {w | C.dist γ0 w ≤ rl}, ‖f w‖ ∂C.vol := hlip
        _ ≤ |cl| * C.dist γ0 γu * ∫ w in {w | C.dist γ0 w ≤ rl}, ‖f w‖ ∂C.vol := by
            gcongr
            exact le_abs_self cl
        _ ≤ |cl| * η * J := by gcongr
    have hB0 : ‖eqfN_Psi ((k : ℕ) + 1) (C.Eraw f γ0)‖ ≤ c2 ((k : ℕ) + 1) * (|cc| * J) := by
      refine (hc2 _ _).trans (mul_le_mul_of_nonneg_left ?_ (hc20 _))
      have hloc := hc f hf γ0
      have hI0 : 0 ≤ ∫ w in {w | C.dist γ0 w ≤ rc}, ‖f w‖ ∂C.vol :=
        integral_nonneg fun _ => norm_nonneg _
      have hIJ := hball r hr rc (by linarith [le_abs_self rc, abs_nonneg rl])
      calc ‖C.Eraw f γ0‖ ≤ cc * ∫ w in {w | C.dist γ0 w ≤ rc}, ‖f w‖ ∂C.vol := hloc
        _ ≤ |cc| * ∫ w in {w | C.dist γ0 w ≤ rc}, ‖f w‖ ∂C.vol := by
            gcongr
            exact le_abs_self cc
        _ ≤ |cc| * J := by gcongr
    have hkn : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hc2k := hc20 ((k : ℕ) + 1)
    have hsum : ‖-((C.dist u x)⁻¹ • (C.frame γu : V →L[ℝ] V)
          (fderiv ℝ (fun t => C.geod x t u) (r / C.dist u x) 1)) -
        -(‖x‖⁻¹ • (C.frame γ0 : V →L[ℝ] V) (fderiv ℝ (fun t => C.geod x t 0) (r / ‖x‖) 1))‖ +
        ((k : ℕ) : ℝ) * ‖(C.frame γu : V →L[ℝ] V).comp
            ((fderiv ℝ (fun y => C.geod u (1 - r / C.dist u x) y) x).comp
              ((C.frame x).symm : V →L[ℝ] V)) -
          (C.frame γ0 : V →L[ℝ] V).comp ((fderiv ℝ (fun y => C.geod 0 (1 - r / ‖x‖) y) x).comp
              ((C.frame x).symm : V →L[ℝ] V))‖ ≤ η * (n + 1) := by
      have hm := mul_le_mul hkn hjac (norm_nonneg _) (by positivity)
      linarith only [hm, hav]
    have hcc : |cc| * (n + 1) ≤ |cc| * (n + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg cc)
    have hK : |cl| + |cc| * (n + 1) ≤ K0 := by rw [hK0]; linarith
    have hNum := radial_lipschitz_bound hc2k hη.le hJ0 hK
    have hBPos := mul_nonneg hc2k (mul_nonneg (abs_nonneg cc) hJ0)
    exact (add_le_add hAB (mul_le_mul hB0 hsum (add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))) hBPos)).trans hNum
  have hfin : Ct * (η * K0 * J * R) ≤ ε * J := by
    have h1 : η * ((R + 1) * (Ct + 1) * K0) = ε := by
      rw [hη_def]
      field_simp
    have h2 : Ct * R ≤ (R + 1) * (Ct + 1) := by nlinarith
    have h3 : Ct * (η * K0 * R) ≤ ε := by
      calc Ct * (η * K0 * R) = η * K0 * (Ct * R) := by ring
        _ ≤ η * K0 * ((R + 1) * (Ct + 1)) := by gcongr
        _ = ε := by rw [← h1]; ring
    calc Ct * (η * K0 * J * R) = Ct * (η * K0 * R) * J := by ring
      _ ≤ ε * J := mul_le_mul_of_nonneg_right h3 hJ0
  set T := C.tailR u R (C.Eraw f) x + C.tailR 0 R (C.Eraw f) x
  calc ‖C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) x - C.Iraw (C.Eraw f) x‖ₑ ≤
        ∑ k : Fin (n + 1),
          ‖WithLp.ofLp (C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) x - C.Iraw (C.Eraw f) x) k‖ₑ :=
        enorm_lam_le _
    _ ≤ ∑ k : Fin (n + 1), (ENNReal.ofReal (c1 k * ((c2 ((k : ℕ) + 1) * η * K0 * J) * R)) +
          ENNReal.ofReal (c1 k * c2 ((k : ℕ) + 1)) * T) := by
        refine Finset.sum_le_sum fun k _ => (hk k).trans_eq ?_
        rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul (hc10 k), ENNReal.ofReal_mul (hc10 k)]
    _ = ENNReal.ofReal (Ct * (η * K0 * J * R)) + ENNReal.ofReal Ct * T := by
        have hA : (∑ k : Fin (n + 1), ENNReal.ofReal (c1 k * (c2 ((k : ℕ) + 1) * η * K0 * J * R))) =
            ENNReal.ofReal (Ct * (η * K0 * J * R)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun k : Fin (n + 1) => c1 k * (c2 ((k : ℕ) + 1) * η * K0 * J * R))
            (fun k _ => mul_nonneg (hc10 k) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hc20 _) hη.le) hK0p.le) hJ0) hR)), hCt, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        have hB : (∑ k : Fin (n + 1), ENNReal.ofReal (c1 k * c2 ((k : ℕ) + 1))) = ENNReal.ofReal Ct := by
          rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun k : Fin (n + 1) => c1 k * c2 ((k : ℕ) + 1)) (fun k _ => mul_nonneg (hc10 k) (hc20 _)), hCt]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA,hB]

    _ ≤ ENNReal.ofReal ε * ∫⁻ w in S, ‖f w‖ₑ ∂C.vol + ENNReal.ofReal Ct * T := by
        gcongr
        calc ENNReal.ofReal (Ct * (η * K0 * J * R)) ≤ ENNReal.ofReal (ε * J) :=
              ENNReal.ofReal_le_ofReal hfin
          _ = ENNReal.ofReal ε * ENNReal.ofReal J := ENNReal.ofReal_mul hε.le
          _ ≤ ENNReal.ofReal ε * ∫⁻ w in S, ‖f w‖ₑ ∂C.vol := by gcongr

end Chart

end Bost.Lafforgue

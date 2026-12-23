module

public import Bost.Lafforgue.Poincare.Cartan

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem finiteDimensional_alt (k : ℕ) : FiniteDimensional ℂ (Alt V k) :=
  LinearEquiv.finiteDimensional (toFib V k).symm

theorem continuous_toFib (k : ℕ) : Continuous (toFib V k) := by
  have := finiteDimensional_alt (V := V) k
  exact LinearMap.continuous_of_finiteDimensional (toFib V k).toLinearMap

theorem continuous_toFib_symm (k : ℕ) : Continuous (toFib V k).symm :=
  LinearMap.continuous_of_finiteDimensional (toFib V k).symm.toLinearMap

theorem exists_toFib_bound (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ β : Alt V k, ‖toFib V k β‖ ≤ c * ‖β‖ := by
  have := finiteDimensional_alt (V := V) k
  let L : Alt V k →L[ℂ] Fib V k := LinearMap.toContinuousLinearMap (toFib V k).toLinearMap
  exact ⟨‖L‖, L.opNorm_nonneg, fun β => by simpa [L] using L.le_opNorm β⟩

theorem exists_toFib_symm_bound (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Fib V k, ‖(toFib V k).symm v‖ ≤ c * ‖v‖ := by
  let L : Fib V k →L[ℂ] Alt V k := LinearMap.toContinuousLinearMap (toFib V k).symm.toLinearMap
  exact ⟨‖L‖, L.opNorm_nonneg, fun v => by simpa [L] using L.le_opNorm v⟩

theorem enorm_le_ofReal_mul {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {a : E} {b : F} {c : ℝ} (hc : 0 ≤ c) (h : ‖a‖ ≤ c * ‖b‖) :
    ‖a‖ₑ ≤ ENNReal.ofReal c * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

theorem enorm_lam_le (v : Lam V) :
    ‖v‖ₑ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp v k‖ₑ := by
  have h : ‖v‖ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp v k‖ := by
    have h1 := PiLp.norm_sq_eq_of_L2 _ v
    have h2 : ∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp v k‖ ^ 2 ≤
        (∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp v k‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 (h1.trans_le h2)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (∑ k : Fin (Module.finrank ℝ V + 1),
        ‖WithLp.ofLp v k‖) := ENNReal.ofReal_le_ofReal h
    _ = ∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp v k‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact Finset.sum_congr rfl fun k _ => ofReal_norm _

theorem enorm_clm_intervalIntegral_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Λ : E →L[ℝ] F) (g : ℝ → E) :
    ‖Λ (∫ t in (0 : ℝ)..1, g t)‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖Λ (g t)‖ₑ := by
  by_cases hg : IntervalIntegrable g volume 0 1
  · rw [← Λ.intervalIntegral_comp_comm hg, intervalIntegral.integral_of_le zero_le_one]
    exact enorm_integral_le_lintegral_enorm _
  · rw [intervalIntegral.integral_undef hg, map_zero, enorm_zero]
    exact zero_le

omit [FiniteDimensional ℝ V] in
theorem comp_comp_alt {k : ℕ} (g : Alt V k) (f f' : V →L[ℝ] V) :
    (g.compContinuousLinearMap f).compContinuousLinearMap f' =
      g.compContinuousLinearMap (f.comp f') := by
  ext m
  simp [Function.comp_def]

omit [FiniteDimensional ℝ V] in
theorem zero_comp_alt {k : ℕ} (f : V →L[ℝ] V) :
    (0 : Alt V k).compContinuousLinearMap f = 0 := by
  ext m
  simp

variable {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem fderiv_geod_zero_t (x : V) (t : ℝ) : fderiv ℝ (fun s : ℝ => C.geod 0 s x) t 1 = x := by
  have h : (fun s : ℝ => C.geod 0 s x) = fun s => s • x := funext fun s => C.geod_zero_left s x
  rw [h, ((hasDerivAt_id' t).smul_const x).hasFDerivAt.fderiv]
  simp

theorem fderiv_geod_zero_x (t : ℝ) (x : V) :
    fderiv ℝ (fun y => C.geod 0 t y) x = t • ContinuousLinearMap.id ℝ V := by
  have h : (fun y => C.geod 0 t y) = fun y => t • y := funext fun y => C.geod_zero_left t y
  rw [h]
  exact ((hasFDerivAt_id x).const_smul t).fderiv

theorem radialAt_zero (ω : TForm V) (k : ℕ) (x : V) :
    C.radialAt 0 ω k x = ∫ t in (0 : ℝ)..1,
      ((ω (k + 1) (t • x)).curryLeft x).compContinuousLinearMap
        (t • ContinuousLinearMap.id ℝ V) := by
  simp only [radialAt]
  congr 1
  funext t
  rw [C.fderiv_geod_zero_t, C.fderiv_geod_zero_x, C.geod_zero_left]

theorem unfrm_apply_of_lt (f : V → Lam V) {j : ℕ} (hj : j < Module.finrank ℝ V + 1) (A : V) :
    C.unfrm f j A = ((toFib V j).symm (WithLp.ofLp (f A) ⟨j, hj⟩)).compContinuousLinearMap
      (C.frame A : V →L[ℝ] V) := by
  simp [unfrm, hj]

theorem unfrm_apply_of_not_lt (f : V → Lam V) {j : ℕ} (hj : ¬ j < Module.finrank ℝ V + 1)
    (A : V) : C.unfrm f j A = 0 := by
  simp [unfrm, hj]

theorem continuous_unfrm {f : V → Lam V} (hf : Continuous f) (j : ℕ) :
    Continuous (C.unfrm f j) := by
  by_cases hj : j < Module.finrank ℝ V + 1
  · have e : C.unfrm f j = fun A => ((toFib V j).symm (WithLp.ofLp (f A) ⟨j, hj⟩)).compContinuousLinearMap
        (C.frame A : V →L[ℝ] V) := funext (C.unfrm_apply_of_lt f hj)
    rw [e]
    have h1 : Continuous fun A => (toFib V j).symm (WithLp.ofLp (f A) ⟨j, hj⟩) :=
      (continuous_toFib_symm j).comp ((continuous_apply _).comp ((PiLp.continuous_ofLp _ _).comp hf))
    have h2 : Continuous fun A => (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (C.frame A : V →L[ℝ] V) : Alt V j →L[ℝ] Alt V j) :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
        C.contDiff_frame.continuous
    exact h2.clm_apply h1
  · have e : C.unfrm f j = fun _ => 0 := funext (C.unfrm_apply_of_not_lt f hj)
    rw [e]
    exact continuous_const

theorem continuous_radialIntegrand {ω : TForm V} {k : ℕ} (hω : Continuous (ω (k + 1))) :
    Continuous fun p : V × ℝ => ((ω (k + 1) (p.2 • p.1)).curryLeft p.1).compContinuousLinearMap
      (p.2 • ContinuousLinearMap.id ℝ V) := by
  have h1 : Continuous fun p : V × ℝ => ω (k + 1) (p.2 • p.1) :=
    hω.comp (continuous_snd.smul continuous_fst)
  have h2 : Continuous fun p : V × ℝ => (ω (k + 1) (p.2 • p.1)).curryLeft :=
    ContinuousAlternatingMap.curryLeftLI.continuous.comp h1
  have h3 : Continuous fun p : V × ℝ => (ω (k + 1) (p.2 • p.1)).curryLeft p.1 :=
    h2.clm_apply continuous_fst
  have h4 : Continuous fun p : V × ℝ => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (p.2 • ContinuousLinearMap.id ℝ V) : Alt V k →L[ℝ] Alt V k) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      (continuous_snd.smul continuous_const)
  exact h4.clm_apply h3

theorem norm_radialIntegrand_le (f : V → Lam V) (k : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v : Fib V (k + 1), ‖(toFib V (k + 1)).symm v‖ ≤ c * ‖v‖) (x : V) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(((C.unfrm f (k + 1) (t • x)).curryLeft x).compContinuousLinearMap
        (t • ContinuousLinearMap.id ℝ V)).compContinuousLinearMap
          ((C.frame x).symm : V →L[ℝ] V)‖ ≤ c * ‖x‖ * ‖f (t • x)‖ := by
  by_cases hj : k + 1 < Module.finrank ℝ V + 1
  · rw [C.unfrm_apply_of_lt f hj, ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
      comp_comp_alt, comp_comp_alt]
    set β := (toFib V (k + 1)).symm (WithLp.ofLp (f (t • x)) ⟨k + 1, hj⟩)
    set F : V →L[ℝ] V := (C.frame (t • x) : V →L[ℝ] V) with hF
    have hFx : ‖F x‖ = ‖x‖ := by
      have h := C.norm_frame_deriv_geod 0 x t
      rw [C.fderiv_geod_zero_t, C.geod_zero_left, C.dist_zero_left] at h
      exact h
    have hFL : ‖(F.comp (t • ContinuousLinearMap.id ℝ V)).comp
        ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 1 := by
      have e : (F.comp (t • ContinuousLinearMap.id ℝ V)).comp ((C.frame x).symm : V →L[ℝ] V) =
          t • F.comp ((C.frame x).symm : V →L[ℝ] V) := by
        ext v
        simp
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖F.comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 1 * 1 :=
            mul_le_mul ht.2 (C.norm_frame_smul_le x t ht) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hβ : ‖β‖ ≤ c * ‖f (t • x)‖ :=
      (hc _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hc0)
    calc _ ≤ ‖β.curryLeft (F x)‖ * ‖(F.comp (t • ContinuousLinearMap.id ℝ V)).comp
            ((C.frame x).symm : V →L[ℝ] V)‖ ^ Fintype.card (Fin k) :=
          ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (‖β‖ * ‖F x‖) * 1 := by
          gcongr
          · exact (β.curryLeft.le_opNorm _).trans_eq
              (by rw [ContinuousAlternatingMap.norm_curryLeft])
          · exact pow_le_one₀ (norm_nonneg _) hFL
      _ ≤ c * ‖x‖ * ‖f (t • x)‖ := by
          rw [mul_one, hFx]
          calc ‖β‖ * ‖x‖ ≤ (c * ‖f (t • x)‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
            _ = c * ‖x‖ * ‖f (t • x)‖ := by ring
  · rw [C.unfrm_apply_of_not_lt f hj, ContinuousAlternatingMap.curryLeft_zero,
      zero_apply, zero_comp_alt, zero_comp_alt, norm_zero]
    exact mul_nonneg (mul_nonneg hc0 (norm_nonneg _)) (norm_nonneg _)

theorem Iraw_enorm_le : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (y : V → Lam V) (x : V),
    ‖C.Iraw y x‖ₑ ≤ c * ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • x)‖ₑ := by
  choose c1 hc10 hc1 using fun k : ℕ => exists_toFib_bound (V := V) k
  choose c2 hc20 hc2 using fun k : ℕ => exists_toFib_symm_bound (V := V) k
  refine ⟨∑ k : Fin (Module.finrank ℝ V + 1),
    ENNReal.ofReal (c1 k) * ENNReal.ofReal (c2 ((k : ℕ) + 1)), ?_, ?_⟩
  · exact ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  intro y x
  set I := ∫⁻ t in Ioc (0 : ℝ) 1, ‖y (t • x)‖ₑ
  have hk : ∀ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp (C.Iraw y x) k‖ₑ ≤
      ENNReal.ofReal (c1 k) * ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * I := by
    intro k
    have e : WithLp.ofLp (C.Iraw y x) k = toFib V k ((C.radialAt 0 (C.unfrm y) k x).compContinuousLinearMap
        ((C.frame x).symm : V →L[ℝ] V)) := rfl
    have hB : ‖(C.radialAt 0 (C.unfrm y) k x).compContinuousLinearMap
        ((C.frame x).symm : V →L[ℝ] V)‖ₑ ≤ ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * I := by
      rw [C.radialAt_zero]
      refine (enorm_clm_intervalIntegral_le (ContinuousAlternatingMap.compContinuousLinearMapCLM
        ((C.frame x).symm : V →L[ℝ] V) : Alt V k →L[ℝ] Alt V k) _).trans ?_
      calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * ‖y (t • x)‖ₑ := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            have := C.norm_radialIntegrand_le y k (hc20 _) (hc2 _) x t (Ioc_subset_Icc_self ht)
            simp only [← ofReal_norm]
            rw [← ENNReal.ofReal_mul (hc20 _),
              ← ENNReal.ofReal_mul (mul_nonneg (hc20 _) (norm_nonneg _))]
            exact ENNReal.ofReal_le_ofReal this
        _ = ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * I :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
    rw [e]
    calc _ ≤ ENNReal.ofReal (c1 k) * ‖(C.radialAt 0 (C.unfrm y) k x).compContinuousLinearMap
          ((C.frame x).symm : V →L[ℝ] V)‖ₑ := enorm_le_ofReal_mul (hc10 _) (hc1 _ _)
      _ ≤ ENNReal.ofReal (c1 k) * (ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * I) := by gcongr
      _ = _ := by ring
  calc ‖C.Iraw y x‖ₑ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖WithLp.ofLp (C.Iraw y x) k‖ₑ :=
        enorm_lam_le _
    _ ≤ ∑ k : Fin (Module.finrank ℝ V + 1),
        ENNReal.ofReal (c1 k) * ENNReal.ofReal (c2 ((k : ℕ) + 1)) * ‖x‖ₑ * I :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

theorem continuous_Iraw {y : V → Lam V} (hy : Continuous y) : Continuous (C.Iraw y) := by
  have hrad : ∀ k : ℕ, Continuous (C.radialAt 0 (C.unfrm y) k) := by
    intro k
    rw [show C.radialAt 0 (C.unfrm y) k = fun x => ∫ t in (0 : ℝ)..1,
        ((C.unfrm y (k + 1) (t • x)).curryLeft x).compContinuousLinearMap
          (t • ContinuousLinearMap.id ℝ V) from funext (C.radialAt_zero _ k)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ((C.unfrm y (k + 1) (t • x)).curryLeft x).compContinuousLinearMap
        (t • ContinuousLinearMap.id ℝ V))
      (continuous_radialIntegrand (C.continuous_unfrm hy (k + 1))) 0 1
  show Continuous fun x => WithLp.toLp 2 fun k : Fin (Module.finrank ℝ V + 1) =>
    toFib V k ((C.radialAt 0 (C.unfrm y) k x).compContinuousLinearMap
      ((C.frame x).symm : V →L[ℝ] V))
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => ?_)
  have hL : Continuous fun x => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((C.frame x).symm : V →L[ℝ] V) : Alt V k →L[ℝ] Alt V k) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      C.contDiff_frame_symm.continuous
  exact (continuous_toFib _).comp (hL.clm_apply (hrad k))

theorem unfrm_add (f g : V → Lam V) : C.unfrm (f + g) = C.unfrm f + C.unfrm g := by
  funext j A
  by_cases hj : j < Module.finrank ℝ V + 1
  · simp only [Pi.add_apply, C.unfrm_apply_of_lt _ hj, WithLp.ofLp_add, map_add]
    ext m
    simp
  · simp [C.unfrm_apply_of_not_lt _ hj]

theorem unfrm_smul (a : ℂ) (f : V → Lam V) : C.unfrm (a • f) = a • C.unfrm f := by
  funext j A
  by_cases hj : j < Module.finrank ℝ V + 1
  · simp only [Pi.smul_apply, C.unfrm_apply_of_lt _ hj, WithLp.ofLp_smul, map_smul]
    ext m
    simp
  · rw [Pi.smul_apply, Pi.smul_apply, C.unfrm_apply_of_not_lt _ hj, C.unfrm_apply_of_not_lt _ hj]
    exact (smul_zero (A := Alt V j) a).symm

theorem frmT_add (η η' : TForm V) : C.frmT (η + η') = C.frmT η + C.frmT η' := by
  funext A
  refine PiLp.ext fun k => ?_
  simp only [frmT, frm, Pi.add_apply, PiLp.add_apply]
  rw [← map_add]
  congr 1

theorem frmT_smul (a : ℂ) (η : TForm V) : C.frmT (a • η) = a • C.frmT η := by
  funext A
  refine PiLp.ext fun k => ?_
  simp only [frmT, frm, Pi.smul_apply, PiLp.smul_apply]
  rw [← map_smul]
  congr 1

theorem radialAt_zero_add {ω ω' : TForm V} (k : ℕ) (hω : Continuous (ω (k + 1)))
    (hω' : Continuous (ω' (k + 1))) (x : V) :
    C.radialAt 0 (ω + ω') k x = C.radialAt 0 ω k x + C.radialAt 0 ω' k x := by
  rw [C.radialAt_zero, C.radialAt_zero, C.radialAt_zero, ← intervalIntegral.integral_add]
  · congr 1
  · exact ((continuous_radialIntegrand hω).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact ((continuous_radialIntegrand hω').comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

theorem radialAt_zero_smul (a : ℂ) (ω : TForm V) (k : ℕ) (x : V) :
    C.radialAt 0 (a • ω) k x = a • C.radialAt 0 ω k x := by
  rw [C.radialAt_zero, C.radialAt_zero, ← intervalIntegral.integral_smul]
  congr 1

theorem Iraw_add {y y' : V → Lam V} (hy : Continuous y) (hy' : Continuous y') :
    C.Iraw (y + y') = C.Iraw y + C.Iraw y' := by
  have h : C.radialAt 0 (C.unfrm (y + y')) =
      C.radialAt 0 (C.unfrm y) + C.radialAt 0 (C.unfrm y') := by
    funext k x
    rw [C.unfrm_add]
    exact C.radialAt_zero_add k (C.continuous_unfrm hy _) (C.continuous_unfrm hy' _) x
  simp only [Iraw, h, C.frmT_add]

theorem Iraw_smul (a : ℂ) (y : V → Lam V) : C.Iraw (a • y) = a • C.Iraw y := by
  have h : C.radialAt 0 (C.unfrm (a • y)) = a • C.radialAt 0 (C.unfrm y) := by
    funext k x
    rw [C.unfrm_smul]
    exact C.radialAt_zero_smul a _ k x
  simp only [Iraw, h, C.frmT_smul]

end Chart

end Bost.Lafforgue

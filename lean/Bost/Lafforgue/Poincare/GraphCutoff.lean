module

public import Bost.Lafforgue.Poincare.RadialPoint
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace GraphCutoff

theorem norm_le_card_mul {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, NormedAddCommGroup (β i)]
    (x : PiLp 2 β) (a : ℝ) (ha : 0 ≤ a) (h : ∀ i, ‖x i‖ ≤ a) :
    ‖x‖ ≤ Fintype.card ι * a := by
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, a ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = Fintype.card ι * a ^ 2 := by simp
    _ ≤ (Fintype.card ι * a) ^ 2 := by
        rw [mul_pow]
        gcongr
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h0
          nlinarith

noncomputable def bump : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def cut (R : ℝ) (A : V) : ℝ := (bump (V := V)) (R⁻¹ • A)

omit [FiniteDimensional ℝ V] in
theorem contDiff_cut (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut (V := V) R) := by
  show ContDiff ℝ _ fun A : V => (bump (V := V)) (R⁻¹ • A)
  exact (bump (V := V)).contDiff.comp (contDiff_const_smul _)

theorem hasCompactSupport_cut {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (cut (V := V) R) := by
  show HasCompactSupport fun A : V => (bump (V := V)) (R⁻¹ • A)
  exact (bump (V := V)).hasCompactSupport.comp_smul (inv_ne_zero hR)

omit [FiniteDimensional ℝ V] in
theorem cut_nonneg (R : ℝ) (A : V) : 0 ≤ cut R A := (bump (V := V)).nonneg

omit [FiniteDimensional ℝ V] in
theorem cut_le_one (R : ℝ) (A : V) : cut R A ≤ 1 := (bump (V := V)).le_one

omit [FiniteDimensional ℝ V] in
theorem cut_eq_one {R : ℝ} (hR : 0 < R) {A : V} (hA : ‖A‖ ≤ R) : cut R A = 1 := by
  apply (bump (V := V)).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  rw [inv_mul_le_iff₀ hR]
  simpa [bump] using hA

theorem exists_norm_fderiv_cut_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ A : V, ‖fderiv ℝ (cut R) A‖ ≤ B * R⁻¹ := by
  have hc : Continuous (fderiv ℝ (bump (V := V))) :=
    ((bump (V := V)).contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support
    ((bump (V := V)).hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max B 0, le_max_right _ _, fun R hR A => ?_⟩
  have hd : HasFDerivAt (cut (V := V) R)
      ((fderiv ℝ (bump (V := V)) (R⁻¹ • A)).comp (R⁻¹ • ContinuousLinearMap.id ℝ V)) A := by
    have h1 : HasFDerivAt (fun A : V => R⁻¹ • A) (R⁻¹ • ContinuousLinearMap.id ℝ V) A :=
      (hasFDerivAt_id A).const_smul R⁻¹
    exact (((bump (V := V)).contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt.comp A h1
  rw [hd.fderiv]
  calc ‖(fderiv ℝ (bump (V := V)) (R⁻¹ • A)).comp (R⁻¹ • ContinuousLinearMap.id ℝ V)‖
      ≤ ‖fderiv ℝ (bump (V := V)) (R⁻¹ • A)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ V‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max B 0 * R⁻¹ := by
        gcongr
        · exact (hB _).trans (le_max_left _ _)
        · calc ‖R⁻¹ • ContinuousLinearMap.id ℝ V‖ ≤ ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ V‖ :=
                ContinuousLinearMap.opNorm_smul_le _ _
            _ ≤ R⁻¹ * 1 := by
                rw [Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
                gcongr
                exact ContinuousLinearMap.norm_id_le
            _ = R⁻¹ := mul_one _

theorem tendsto_eLpNorm_of_dominated {α E F : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {G : α → E} (hG : MemLp G p μ) {h : ℕ → α → F} (hmeas : ∀ m, AEStronglyMeasurable (h m) μ)
    (hle : ∀ m a, ‖h m a‖ ≤ ‖G a‖) (hlim : ∀ a, Tendsto (fun m => h m a) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (h m) p μ) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1 : Tendsto (fun m => ∫⁻ a, ‖h m a‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (fun a => ‖G a‖ₑ ^ p.toReal)
      (fun m => (hmeas m).enorm.pow_const _)
      (fun m => Eventually.of_forall fun a => ENNReal.rpow_le_rpow
        (enorm_le_iff_norm_le.2 (hle m a)) hpr.le)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hG.eLpNorm_lt_top).ne
      (Eventually.of_forall fun a => by
        have h3 := (continuous_enorm.tendsto (0 : F)).comp (hlim a)
        rw [enorm_zero] at h3
        exact (ENNReal.continuous_rpow_const.tendsto 0).comp h3)
    simpa [ENNReal.zero_rpow_of_pos hpr] using this
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hpr)] at h2
  refine h2.congr fun m => ?_
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hmeas m)]

omit [FiniteDimensional ℝ V] in
theorem norm_cut_le (R : ℝ) (A : V) : ‖((cut R A : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cut_nonneg _ _)]
  exact cut_le_one _ _

omit [FiniteDimensional ℝ V] in
theorem norm_cut_sub_one_le (R : ℝ) (A : V) : ‖((cut R A : ℝ) : ℂ) - 1‖ ≤ 1 := by
  have h0 := cut_nonneg R A
  have h1 := cut_le_one R A
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

omit [FiniteDimensional ℝ V] in
theorem continuous_cut (R : ℝ) : Continuous fun A : V => ((cut R A : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (contDiff_cut R).continuous

omit [FiniteDimensional ℝ V] in
theorem differentiable_cut (R : ℝ) : Differentiable ℝ (cut (V := V) R) :=
  (contDiff_cut R).differentiable (by simp)

omit [FiniteDimensional ℝ V] in
theorem eventually_cut_eq_one (A : V) : ∀ᶠ m : ℕ in atTop, cut ((m : ℝ) + 1) A = 1 := by
  refine eventually_atTop.2 ⟨⌈‖A‖⌉₊, fun m hm => cut_eq_one (by positivity) ?_⟩
  have h3 := Nat.le_ceil ‖A‖
  have h4 : (⌈‖A‖⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem isTest_smulFun_cut {η : TForm V} (hη : η.Smooth) {R : ℝ} (hR : R ≠ 0) :
    (TForm.smulFun (cut R) η).IsTest := by
  intro k
  refine ⟨(contDiff_cut R).smul (hη k), (hasCompactSupport_cut hR).mono fun A hA => ?_⟩
  intro h0
  apply hA
  show cut R A • η k A = 0
  ext v
  simp [h0]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem continuous_wt (s : ℝ) : Continuous (wt (V := V) s) := by
  unfold wt
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem extDeriv_const {k : ℕ} (a : Alt V k) : extDeriv (fun _ : V => a) = 0 := by
  funext A
  show ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (fun _ : V => a) A) = 0
  rw [fderiv_const_apply, map_zero]

theorem d_zero : (0 : TForm V).d = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k => exact extDeriv_const (V := V) (0 : Alt V k)

theorem d_constForm (c : ℂ) : (constForm (V := V) c).d = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact extDeriv_const (V := V) (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c)
    | succ k => exact extDeriv_const (V := V) (0 : Alt V (k + 1))

theorem constForm_eq_smul (c : ℂ) : constForm (V := V) c = c • constForm 1 := by
  funext k A
  cases k with
  | zero =>
    show ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c =
      c • ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
    ext v
    simp
  | succ k =>
    show (0 : Alt V (k + 1)) = c • (0 : Alt V (k + 1))
    ext v
    simp

theorem constForm_zero : constForm (V := V) 0 = 0 := by
  funext k A
  cases k with
  | zero =>
    show ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (0 : ℂ) = 0
    ext v
    simp
  | succ k => rfl

theorem smooth_constForm (c : ℂ) : (constForm (V := V) c).Smooth := by
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    show ContDiff ℝ _ fun _ : V => (0 : Alt V (k + 1))
    exact contDiff_const

theorem isTest_zero : (0 : TForm V).IsTest := fun k => by
  refine ⟨?_, HasCompactSupport.zero⟩
  show ContDiff ℝ _ fun _ : V => (0 : Alt V k)
  exact contDiff_const

theorem isTest_d {ω : TForm V} (hω : ω.IsTest) : ω.d.IsTest := by
  intro k
  cases k with
  | zero => exact isTest_zero (V := V) 0
  | succ k =>
    have h1 := (contDiff_infty_iff_fderiv.1 (hω k).1).2
    refine ⟨?_, ?_⟩
    · show ContDiff ℝ _ fun A =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (ω k) A)
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp h1
    · show HasCompactSupport fun A =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (ω k) A)
      exact ((hω k).2.fderiv (𝕜 := ℝ)).comp_left (map_zero _)

theorem d_d {ω : TForm V} (hω : ω.Smooth) : ω.d.d = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact extDeriv_const (V := V) (0 : Alt V 0)
    | succ k =>
      have h2 : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top
      exact extDeriv_extDeriv (hω k) h2

end GraphCutoff

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_frame_symm_le (A : V) : ‖((C.frame A).symm : V →L[ℝ] V)‖ ≤ 1 := by
  have h := C.norm_frame_smul_le A 0 ⟨le_rfl, zero_le_one⟩
  rwa [zero_smul, C.frame_zero, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.id_comp] at h

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_frm {k : ℕ} {ω : V → Alt V k} (hω : Continuous ω) : Continuous (C.frm ω) := by
  have hF : Continuous fun A => ((C.frame A).symm : V →L[ℝ] V) :=
    C.contDiff_frame_symm.continuous
  have h1 : Continuous fun A =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM ((C.frame A).symm : V →L[ℝ] V) (ω A) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp hF).clm_apply hω
  exact (continuous_toFib k).comp h1

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_frmT {ω : TForm V} (hω : ∀ k, Continuous (ω k)) : Continuous (C.frmT ω) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => C.continuous_frm (hω k))

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_d {ω : TForm V} (hω : ω.Smooth) : ∀ k, Continuous (ω.d k) := by
  intro k
  cases k with
  | zero => exact continuous_const
  | succ k =>
    show Continuous fun A => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ
      (fderiv ℝ (ω k) A)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).continuous.comp
      ((hω k).continuous_fderiv (by simp))

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_sub (ω η : TForm V) : C.frmT (ω - η) = C.frmT ω - C.frmT η := by
  funext A
  refine PiLp.ext fun k => ?_
  simp only [frmT, frm, PiLp.toLp_apply, PiLp.sub_apply, Pi.sub_apply, ← map_sub]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_zero : C.frmT (0 : TForm V) = 0 := by
  have h := C.frmT_sub 0 0
  rwa [sub_self, sub_self] at h

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_smulFun (f : V → ℝ) (ω : TForm V) (A : V) :
    C.frmT (TForm.smulFun f ω) A = (f A : ℂ) • C.frmT ω A := by
  refine PiLp.ext fun k => ?_
  simp only [frmT, frm, TForm.smulFun, PiLp.toLp_apply, PiLp.smul_apply, ← map_smul]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem d_smulFun (f : V → ℝ) (ω : TForm V) (hf : Differentiable ℝ f)
    (hω : ∀ k, Differentiable ℝ (ω k)) :
    (TForm.smulFun f ω).d = TForm.smulFun f ω.d + TForm.wedge (fderiv ℝ f) ω := by
  funext k A
  cases k with
  | zero =>
    show (0 : Alt V 0) = f A • (0 : Alt V 0) + (0 : Alt V 0)
    ext v
    simp
  | succ k =>
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun y => f y • ω k y) A) =
      f A • ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ω k) A) +
        wedge1 (fderiv ℝ f A) (ω k A)
    rw [fderiv_fun_smul (hf A) (hω k A), ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wedge1_comp {k : ℕ} (α : V →L[ℝ] ℝ) (ω : Alt V k) (L : V →L[ℝ] V) :
    (wedge1 α ω).compContinuousLinearMap L =
      wedge1 (α.comp L) (ω.compContinuousLinearMap L) := by
  ext v
  simp only [wedge1, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.smul_apply]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_norm_frmT_wedge_le_framed : ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : V → V →L[ℝ] ℝ) (ω : TForm V) (A : V),
    ‖C.frmT (TForm.wedge α ω) A‖ ≤ K * (‖(α A).comp ((C.frame A).symm : V →L[ℝ] V)‖ * ‖C.frmT ω A‖) := by
  have hc : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : V →L[ℝ] ℝ) (b : Alt V k),
      ‖toFib V (k + 1) (wedge1 a b)‖ ≤ c * (‖a‖ * ‖toFib V k b‖) := by
    intro k
    obtain ⟨c1, hc1, h1⟩ := exists_toFib_bound (V := V) (k + 1)
    obtain ⟨c2, hc2, h2'⟩ := exists_toFib_symm_bound (V := V) k
    have h2 : ∀ b : Alt V k, ‖b‖ ≤ c2 * ‖toFib V k b‖ := fun b => by
      simpa using h2' (toFib V k b)
    refine ⟨c1 * (k + 1) * c2, by positivity, fun a b => ?_⟩
    calc ‖toFib V (k + 1) (wedge1 a b)‖ ≤ c1 * ‖wedge1 a b‖ := h1 _
      _ ≤ c1 * ((k + 1) * ‖a.smulRight b‖) := by
          gcongr
          exact ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
      _ = c1 * ((k + 1) * (‖a‖ * ‖b‖)) := by rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ c1 * ((k + 1) * (‖a‖ * (c2 * ‖toFib V k b‖))) := by gcongr; exact h2 b
      _ = c1 * (k + 1) * c2 * (‖a‖ * ‖toFib V k b‖) := by ring
  choose c hc0 hc using hc
  set n := Module.finrank ℝ V
  set K0 := ∑ k ∈ Finset.range (n + 1), c k
  have hK0 : 0 ≤ K0 := Finset.sum_nonneg fun k _ => hc0 k
  refine ⟨(n + 1) * K0, by positivity, fun α ω A => ?_⟩
  have hcomp : ∀ j : Fin (n + 1),
      ‖C.frmT (TForm.wedge α ω) A j‖ ≤ K0 * (‖(α A).comp ((C.frame A).symm : V →L[ℝ] V)‖ * ‖C.frmT ω A‖) := by
    intro j
    obtain ⟨m, hm⟩ := j
    cases m with
    | zero =>
      have : C.frmT (TForm.wedge α ω) A ⟨0, hm⟩ = 0 := by
        show toFib V 0 ((0 : Alt V 0).compContinuousLinearMap _) = 0
        rw [show (0 : Alt V 0).compContinuousLinearMap ((C.frame A).symm : V →L[ℝ] V) = 0 by
          ext v
          simp]
        exact map_zero _
      rw [this, norm_zero]
      positivity
    | succ k =>
      have hk : k < n + 1 := by omega
      have he : C.frmT (TForm.wedge α ω) A ⟨k + 1, hm⟩ =
          toFib V (k + 1) (wedge1 ((α A).comp ((C.frame A).symm : V →L[ℝ] V))
            ((ω k A).compContinuousLinearMap ((C.frame A).symm : V →L[ℝ] V))) := by
        simp only [frmT, frm, TForm.wedge, PiLp.toLp_apply]
        rw [wedge1_comp]
      have hω : toFib V k ((ω k A).compContinuousLinearMap ((C.frame A).symm : V →L[ℝ] V)) =
          C.frmT ω A ⟨k, hk⟩ := rfl
      rw [he]
      refine (hc k _ _).trans ?_
      rw [hω]
      have hck : c k ≤ K0 := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_range.2 hk)
      have hω' : ‖C.frmT ω A ⟨k, hk⟩‖ ≤ ‖C.frmT ω A‖ := PiLp.norm_apply_le _ _
      gcongr
  have := GraphCutoff.norm_le_card_mul (C.frmT (TForm.wedge α ω) A) _ (by positivity) hcomp
  simpa [Fintype.card_fin, mul_assoc] using this

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_norm_frmT_wedge_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : V → V →L[ℝ] ℝ) (ω : TForm V) (A : V),
    ‖C.frmT (TForm.wedge α ω) A‖ ≤ K * (‖α A‖ * ‖C.frmT ω A‖) := by
  obtain ⟨K,hK,hb⟩ := C.exists_norm_frmT_wedge_le_framed
  refine ⟨K,hK,fun α ω A => (hb α ω A).trans ?_⟩
  have hα : ‖(α A).comp ((C.frame A).symm : V →L[ℝ] V)‖ ≤ ‖α A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (C.norm_frame_symm_le A) (norm_nonneg (α A)))
  gcongr

theorem coeFn_ambOf {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    ((C.ambOf f : C.Amb) : V → Lam V) =ᵐ[C.vol] f := by
  simp only [ambOf, hf, ↓reduceDIte]
  exact AEEqFun.coeFn_mk f hf

theorem eq_ambOf {u : C.Amb} {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (h : (u : V → Lam V) =ᵐ[C.vol] f) : u = C.ambOf f :=
  AEEqFun.ext (h.trans (C.coeFn_ambOf hf).symm)

theorem amb_add_smul (a b : ℂ) (f : C.Amb) : (a + b) • f = a • f + b • f := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul (a + b) f, AEEqFun.coeFn_add (a • f) (b • f),
    AEEqFun.coeFn_smul a f, AEEqFun.coeFn_smul b f] with A h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, add_smul]

theorem amb_zero_smul (f : C.Amb) : (0 : ℂ) • f = 0 := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul (0 : ℂ) f, AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)]
    with A h1 h2
  rw [h1, h2, Pi.smul_apply, zero_smul, Pi.zero_apply]

theorem amb_smul_smul (a b : ℂ) (f : C.Amb) : a • b • f = (a * b) • f := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul a (b • f), AEEqFun.coeFn_smul b f,
    AEEqFun.coeFn_smul (a * b) f] with A h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, Pi.smul_apply, Pi.smul_apply, smul_smul]

theorem amb_smul_sub (c : ℂ) (f g : C.Amb) : c • (f - g) = c • f - c • g := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul c (f - g), AEEqFun.coeFn_sub f g,
    AEEqFun.coeFn_sub (c • f) (c • g), AEEqFun.coeFn_smul c f, AEEqFun.coeFn_smul c g]
    with A h1 h2 h3 h4 h5
  rw [h1, h3, Pi.smul_apply, h2, Pi.sub_apply, Pi.sub_apply, h4, h5, Pi.smul_apply,
    Pi.smul_apply, smul_sub]

theorem amb_smul_zero (c : ℂ) : c • (0 : C.Amb) = 0 := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul c (0 : C.Amb), AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)]
    with A h1 h2
  rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]

theorem amb_coe_smul {s : ℝ} {p : ℝ≥0∞} (c : ℂ) (w : C.wLp s p) :
    ((c • w : C.wLp s p) : C.Amb) = c • (w : C.Amb) := rfl

theorem ambOf_add {f g : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (hg : AEStronglyMeasurable g C.vol) : C.ambOf (f + g) = C.ambOf f + C.ambOf g := by
  refine (C.eq_ambOf (hf.add hg) ?_).symm
  filter_upwards [AEEqFun.coeFn_add (C.ambOf f) (C.ambOf g), C.coeFn_ambOf hf, C.coeFn_ambOf hg]
    with A h1 h2 h3
  simp only [Pi.add_apply] at h1 ⊢
  rw [h1, h2, h3]

theorem ambOf_sub {f g : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (hg : AEStronglyMeasurable g C.vol) : C.ambOf (f - g) = C.ambOf f - C.ambOf g := by
  refine (C.eq_ambOf (hf.sub hg) ?_).symm
  filter_upwards [AEEqFun.coeFn_sub (C.ambOf f) (C.ambOf g), C.coeFn_ambOf hf, C.coeFn_ambOf hg]
    with A h1 h2 h3
  simp only [Pi.sub_apply] at h1 ⊢
  rw [h1, h2, h3]

theorem ambOf_smul (c : ℂ) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.ambOf (c • f) = c • C.ambOf f := by
  refine (C.eq_ambOf (hf.const_smul c) ?_).symm
  filter_upwards [AEEqFun.coeFn_smul c (C.ambOf f), C.coeFn_ambOf hf] with A h1 h2
  simp only [Pi.smul_apply] at h1 ⊢
  rw [h1, h2]

theorem ambOf_zero : C.ambOf (0 : V → Lam V) = 0 :=
  (C.eq_ambOf aestronglyMeasurable_const AEEqFun.coeFn_zero).symm

theorem tendsto_wLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → C.wLp s p} {v : C.wLp s p}
    {f : ℕ → V → Lam V} {g : V → Lam V} (hu : ∀ m, ((u m : C.Amb) : V → Lam V) =ᵐ[C.vol] f m)
    (hv : ((v : C.Amb) : V → Lam V) =ᵐ[C.vol] g)
    (h : Tendsto (fun m => eLpNorm (fun A => wt s A • (f m A - g A)) p C.vol) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : ∀ m, ‖u m - v‖ = (eLpNorm (fun A => wt s A • (f m A - g A)) p C.vol).toReal := by
    intro m
    rw [C.norm_wLp]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [hu m, hv, AEEqFun.coeFn_sub (u m : C.Amb) (v : C.Amb)] with A h1 h2 h3
    rw [Submodule.coe_sub, h3, Pi.sub_apply, h1, h2]
  simp_rw [he]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h3
  exact h3

theorem mem_wLp_ambOf {s : ℝ} {p : ℝ≥0∞} {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.ambOf f ∈ C.wLp s p ↔ MemLp (fun A => wt s A • f A) p C.vol := by
  change MemLp (fun A => wt s A • ((C.ambOf f : C.Amb) : V → Lam V) A) p C.vol ↔ _
  refine memLp_congr_ae ?_
  filter_upwards [C.coeFn_ambOf hf] with A hA
  rw [hA]

theorem memLp_cut_smul {s : ℝ} {p : ℝ≥0∞} {H : V → Lam V} (hH : Continuous H)
    (hm : MemLp (fun A => wt s A • H A) p C.vol) (R : ℝ) :
    MemLp (fun A => wt s A • (((GraphCutoff.cut R A : ℝ) : ℂ) • H A)) p C.vol := by
  refine hm.of_le
    ((GraphCutoff.continuous_wt s).smul ((GraphCutoff.continuous_cut R).smul hH)).aestronglyMeasurable
    (Eventually.of_forall fun A => ?_)
  rw [norm_smul, norm_smul, norm_smul]
  calc ‖wt s A‖ * (‖((GraphCutoff.cut R A : ℝ) : ℂ)‖ * ‖H A‖) ≤ ‖wt s A‖ * (1 * ‖H A‖) := by
        gcongr
        exact GraphCutoff.norm_cut_le R A
    _ = ‖wt s A‖ * ‖H A‖ := by ring

theorem tendsto_cut_smul {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {H : V → Lam V}
    (hH : Continuous H) (hm : MemLp (fun A => wt s A • H A) p C.vol) :
    Tendsto (fun m : ℕ => eLpNorm (fun A => wt s A •
      ((((GraphCutoff.cut ((m : ℝ) + 1) A : ℝ) : ℂ) - 1) • H A)) p C.vol) atTop (𝓝 0) := by
  refine GraphCutoff.tendsto_eLpNorm_of_dominated hp0 hp hm (fun m => ?_) (fun m A => ?_)
    (fun A => ?_)
  · exact ((GraphCutoff.continuous_wt s).smul
      (((GraphCutoff.continuous_cut _).sub continuous_const).smul hH)).aestronglyMeasurable
  · rw [norm_smul, norm_smul, norm_smul]
    calc ‖wt s A‖ * (‖((GraphCutoff.cut ((m : ℝ) + 1) A : ℝ) : ℂ) - 1‖ * ‖H A‖)
        ≤ ‖wt s A‖ * (1 * ‖H A‖) := by
          gcongr
          exact GraphCutoff.norm_cut_sub_one_le _ A
      _ = ‖wt s A‖ * ‖H A‖ := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [GraphCutoff.eventually_cut_eq_one A] with m hm
    simp [hm]

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_wedge_cut {η : TForm V} (hη : η.Smooth) (R : ℝ) (A : V) :
    C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A =
      C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d A -
        ((GraphCutoff.cut R A : ℝ) : ℂ) • C.frmT η.d A := by
  rw [d_smulFun _ _ (GraphCutoff.differentiable_cut R) fun k => (hη k).differentiable (by simp),
    C.frmT_add, Pi.add_apply, C.frmT_smulFun]
  abel

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_frmT_wedge_cut {η : TForm V} (hη : η.Smooth) {R : ℝ} (hR : R ≠ 0) :
    Continuous (C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η)) := by
  rw [funext (C.frmT_wedge_cut hη R)]
  exact (C.continuous_frmT (continuous_d fun k => (GraphCutoff.isTest_smulFun_cut hη hR k).1)).sub
    ((GraphCutoff.continuous_cut R).smul (C.continuous_frmT (continuous_d hη)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_frmT_wedge_cut_le {K B : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (α : V → V →L[ℝ] ℝ) (ω : TForm V) (A : V),
      ‖C.frmT (TForm.wedge α ω) A‖ ≤ K * (‖α A‖ * ‖C.frmT ω A‖))
    (hB : ∀ R : ℝ, 0 < R → ∀ A : V, ‖fderiv ℝ (GraphCutoff.cut R) A‖ ≤ B * R⁻¹)
    (s : ℝ) (η : TForm V) {R : ℝ} (hR : 0 < R) (A : V) :
    ‖wt s A • C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A‖ ≤
      K * B * R⁻¹ * ‖wt s A • C.frmT η A‖ := by
  have hw : 0 ≤ wt s A := (Real.exp_pos (-(s * ‖A‖))).le
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hw]
  calc wt s A * ‖C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A‖
      ≤ wt s A * (K * (‖fderiv ℝ (GraphCutoff.cut R) A‖ * ‖C.frmT η A‖)) := by
        gcongr
        exact hK _ _ _
    _ ≤ wt s A * (K * ((B * R⁻¹) * ‖C.frmT η A‖)) := by
        gcongr
        exact hB R hR A
    _ = K * B * R⁻¹ * (wt s A * ‖C.frmT η A‖) := by ring

omit [MeasurableSpace V] [BorelSpace V] in
private theorem cut_derivative_difference {η : TForm V} (hη : η.Smooth) (s R : ℝ) :
    (fun A => wt s A • (C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d A-C.frmT η.d A)) =
      (fun A => wt s A • ((((GraphCutoff.cut R A : ℝ) : ℂ)-1) • C.frmT η.d A)) +
      fun A => wt s A • C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A := by
  funext A
  have h := C.frmT_wedge_cut hη R A
  let d := C.frmT η.d A
  let u := C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d A
  let w := C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A
  let c : ℂ := GraphCutoff.cut R A
  change w=u-c • d at h
  change wt s A • (u-d)=wt s A • ((c-1) • d)+wt s A • w
  rw [← smul_add]
  congr 1
  rw [h,sub_smul,one_smul]
  abel

private theorem tendsto_cut_derivative_weighted {s : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (η : TForm V) (hη : η.Smooth)
    (hFm : MemLp (fun A => wt s A • C.frmT η A) p C.vol)
    (hGm : MemLp (fun A => wt s A • C.frmT η.d A) p C.vol) :
    Tendsto (fun m : ℕ => eLpNorm (fun A => wt s A •
      (C.frmT (TForm.smulFun (GraphCutoff.cut ((m : ℝ)+1)) η).d A-C.frmT η.d A)) p C.vol) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hGc := C.continuous_frmT (continuous_d hη)
  obtain ⟨K,hK0,hK⟩ := C.exists_norm_frmT_wedge_le
  obtain ⟨B,hB0,hB⟩ := GraphCutoff.exists_norm_fderiv_cut_le (V := V)
  have hR (m : ℕ) : 0 < (m:ℝ)+1 := by positivity
  have hWc (m : ℕ) := C.continuous_frmT_wedge_cut hη (hR m).ne'
  have hr : Tendsto (fun m : ℕ => K * B * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h6 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K * B)
    simpa [one_div] using h6
  have hWt : Tendsto (fun m : ℕ => ENNReal.ofReal (K * B * ((m : ℝ) + 1)⁻¹) *
      eLpNorm (fun A => wt s A • C.frmT η A) p C.vol) atTop (𝓝 0) := by
    have h7 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr)
      (Or.inr hFm.eLpNorm_lt_top.ne)
    simpa using h7
  have ht2 : Tendsto (fun m : ℕ => eLpNorm (fun A => wt s A •
      (C.frmT (TForm.smulFun (GraphCutoff.cut ((m : ℝ) + 1)) η).d A - C.frmT η.d A)) p C.vol)
      atTop (𝓝 0) := by
    have h8 := (C.tendsto_cut_smul hp0 hp hGc hGm).add hWt
    rw [zero_add] at h8
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h8 (fun m => zero_le)
      (fun m => ?_)
    rw [C.cut_derivative_difference hη s ((m:ℝ)+1)]
    refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((GraphCutoff.continuous_wt s).smul (hWc m)).aestronglyMeasurable
        (Eventually.of_forall (C.norm_frmT_wedge_cut_le hK0 hK hB s η (hR m))) p))
  exact ht2

omit [MeasurableSpace V] [BorelSpace V] in
private theorem cut_form_continuous (η : TForm V) (hη : η.Smooth) {R : ℝ} (hR : R ≠ 0) :
    Continuous (C.frmT (TForm.smulFun (GraphCutoff.cut R) η)) :=
  C.continuous_frmT fun k => ((GraphCutoff.isTest_smulFun_cut hη hR) k).1.continuous

omit [MeasurableSpace V] [BorelSpace V] in
private theorem cut_form_derivative_continuous (η : TForm V) (hη : η.Smooth) {R : ℝ} (hR : R ≠ 0) :
    Continuous (C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d) :=
  C.continuous_frmT (continuous_d fun k => ((GraphCutoff.isTest_smulFun_cut hη hR) k).1)

private theorem cut_form_mem {s : ℝ} {p : ℝ≥0∞} (η : TForm V)
    (hη : η.Smooth) {R : ℝ} (hR : R ≠ 0)
    (h1 : C.ambOf (C.frmT η) ∈ C.wLp s p) :
    C.ambOf (C.frmT (TForm.smulFun (GraphCutoff.cut R) η)) ∈ C.wLp s p := by
  have hF : Continuous (C.frmT η) := C.continuous_frmT fun k => (hη k).continuous
  have hFm := (C.mem_wLp_ambOf hF.aestronglyMeasurable).1 h1
  rw [C.mem_wLp_ambOf (C.cut_form_continuous η hη hR).aestronglyMeasurable]
  refine (C.memLp_cut_smul hF hFm R).ae_eq (Eventually.of_forall fun A => ?_)
  dsimp only
  rw [C.frmT_smulFun]

private theorem cut_form_derivative_mem {s : ℝ} {p : ℝ≥0∞} (η : TForm V)
    (hη : η.Smooth) {R : ℝ} (hR : 0 < R)
    (h1 : C.ambOf (C.frmT η) ∈ C.wLp s p) (h2 : C.ambOf (C.frmT η.d) ∈ C.wLp s p) :
    C.ambOf (C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d) ∈ C.wLp s p := by
  have hF : Continuous (C.frmT η) := C.continuous_frmT fun k => (hη k).continuous
  have hG := C.continuous_frmT (continuous_d hη)
  have hFm := (C.mem_wLp_ambOf hF.aestronglyMeasurable).1 h1
  have hGm := (C.mem_wLp_ambOf hG.aestronglyMeasurable).1 h2
  obtain ⟨K,hK0,hK⟩ := C.exists_norm_frmT_wedge_le
  obtain ⟨B,_,hB⟩ := GraphCutoff.exists_norm_fderiv_cut_le (V := V)
  have hW := C.continuous_frmT_wedge_cut hη hR.ne'
  have hWm := hFm.of_le_mul ((GraphCutoff.continuous_wt s).smul hW).aestronglyMeasurable
    (Eventually.of_forall (C.norm_frmT_wedge_cut_le hK0 hK hB s η hR))
  rw [C.mem_wLp_ambOf (C.cut_form_derivative_continuous η hη hR.ne').aestronglyMeasurable]
  refine ((C.memLp_cut_smul hG hGm R).add hWm).ae_eq (Eventually.of_forall fun A => ?_)
  change wt s A • (((GraphCutoff.cut R A : ℝ) : ℂ) • C.frmT η.d A) +
    wt s A • C.frmT (TForm.wedge (fderiv ℝ (GraphCutoff.cut R)) η) A =
    wt s A • C.frmT (TForm.smulFun (GraphCutoff.cut R) η).d A
  rw [← smul_add,C.frmT_wedge_cut hη]
  congr 1
  abel

private theorem tendsto_cut_form {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (η : TForm V) (hη : η.Smooth) (h1 : C.ambOf (C.frmT η) ∈ C.wLp s p)
    (hR : ∀ m : ℕ, 0 < (m : ℝ)+1) :
    Tendsto (fun m : ℕ => (⟨_,C.cut_form_mem η hη (hR m).ne' h1⟩ : C.wLp s p)) atTop
      (𝓝 (⟨_,h1⟩ : C.wLp s p)) := by
  have hF : Continuous (C.frmT η) := C.continuous_frmT fun k => (hη k).continuous
  have hFm := (C.mem_wLp_ambOf hF.aestronglyMeasurable).1 h1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine C.tendsto_wLp (fun m => C.coeFn_ambOf (C.cut_form_continuous η hη (hR m).ne').aestronglyMeasurable)
    (C.coeFn_ambOf hF.aestronglyMeasurable) ?_
  refine (C.tendsto_cut_smul hp0 hp hF hFm).congr fun m => ?_
  congr 1
  funext A
  rw [C.frmT_smulFun,sub_smul,one_smul]

private theorem tendsto_cut_form_derivative {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (η : TForm V) (hη : η.Smooth) (h1 : C.ambOf (C.frmT η) ∈ C.wLp s p)
    (h2 : C.ambOf (C.frmT η.d) ∈ C.wLp s p)
    (hR : ∀ m : ℕ, 0 < (m : ℝ)+1) :
    Tendsto (fun m : ℕ => (⟨_,C.cut_form_derivative_mem η hη (hR m) h1 h2⟩ : C.wLp s p)) atTop
      (𝓝 (⟨_,h2⟩ : C.wLp s p)) := by
  have hF : Continuous (C.frmT η) := C.continuous_frmT fun k => (hη k).continuous
  have hG := C.continuous_frmT (continuous_d hη)
  have hFm := (C.mem_wLp_ambOf hF.aestronglyMeasurable).1 h1
  have hGm := (C.mem_wLp_ambOf hG.aestronglyMeasurable).1 h2
  exact C.tendsto_wLp
    (fun m => C.coeFn_ambOf (C.cut_form_derivative_continuous η hη (hR m).ne').aestronglyMeasurable)
    (C.coeFn_ambOf hG.aestronglyMeasurable)
    (C.tendsto_cut_derivative_weighted Fact.out hp η hη hFm hGm)

theorem smooth_mem_Edom {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (η : TForm V)
    (hη : η.Smooth) (h1 : C.ambOf (C.frmT η) ∈ C.wLp s p)
    (h2 : C.ambOf (C.frmT η.d) ∈ C.wLp s p) :
    ((⟨_,h1⟩ : C.wLp s p),(⟨_,h2⟩ : C.wLp s p)) ∈ C.Edom s p := by
  let hR (m : ℕ) : 0 < (m : ℝ)+1 := by positivity
  have ht := (C.tendsto_cut_form hp η hη h1 hR).prodMk_nhds
    (C.tendsto_cut_form_derivative hp η hη h1 h2 hR)
  change _ ∈ (C.testGraph s p).topologicalClosure
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe]
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun m => Submodule.subset_span (Set.mem_ofPred.2
    ⟨_,GraphCutoff.isTest_smulFun_cut hη (hR m).ne',rfl,rfl⟩)

end Chart

end Bost.Lafforgue

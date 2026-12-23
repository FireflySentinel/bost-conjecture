module

public import Bost.Lafforgue.Poincare.ActionCore
public import Mathlib.Analysis.Calculus.Deriv.Prod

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
include C in
theorem pt_continuous_inv_smul : Continuous fun q : Q × V => q.1⁻¹ • q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, A₀⟩
  obtain ⟨y, hy⟩ : ∃ y : V, y = g₀⁻¹ • A₀ := ⟨_, rfl⟩
  have hc : Continuous fun q : Q × V => C.dist q.2 (q.1 • y) :=
    C.continuous_dist.comp (continuous_snd.prodMk
      (C.continuous_smul.comp (continuous_fst.prodMk continuous_const)))
  have h1 : Tendsto (fun q : Q × V => C.dist q.2 (q.1 • y)) (𝓝 (g₀, A₀)) (𝓝 0) := by
    have h0 : C.dist (g₀, A₀).2 ((g₀, A₀).1 • y) = 0 := by
      simp only [hy, smul_inv_smul, C.dist_self]
    have := hc.tendsto (g₀, A₀)
    rwa [h0] at this
  have h2 : ∀ q : Q × V, C.dist q.2 (q.1 • y) = ‖(C.sec y)⁻¹ • (q.1⁻¹ • q.2)‖ := by
    intro q
    rw [← C.dist_smul q.1⁻¹, inv_smul_smul, C.dist_comm, C.dist_eq_norm_inv_smul]
  have h3 : Tendsto (fun q : Q × V => (C.sec y)⁻¹ • (q.1⁻¹ • q.2)) (𝓝 (g₀, A₀)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [h2] using h1
  have h4 := ((C.contDiff_smul (C.sec y)).continuous.tendsto 0).comp h3
  rw [C.sec_smul_zero, hy] at h4
  exact h4.congr fun q => by simp only [Function.comp_apply, smul_inv_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_fderiv_zero_apply (h : Q) (z : V) :
    fderiv ℝ (fun B : V => h • B) 0 z =
      fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2) (h • (0 : V), 0, h • z)
        ((0 : V), (1 : ℝ), (0 : V)) := by
  have hγ : HasDerivAt (fun t : ℝ => (h • (0 : V), t, h • z)) ((0 : V), (1 : ℝ), (0 : V)) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_id' _)
      (hasDerivAt_const _ _))
  have hG : HasDerivAt (fun t : ℝ => C.geod (h • 0) t (h • z))
      (fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2) (h • (0 : V), 0, h • z)
        ((0 : V), (1 : ℝ), (0 : V))) 0 :=
    ((C.contDiff_geod.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ
  have hl : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have hS : HasDerivAt (fun t : ℝ => h • (t • z)) (fderiv ℝ (fun B : V => h • B) 0 z) 0 := by
    have h0 : ((0 : ℝ) • z) = 0 := zero_smul ℝ z
    have := (C.differentiable_act h ((0 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [h0] at this
    exact this
  have he : (fun t : ℝ => h • (t • z)) = fun t => C.geod (h • 0) t (h • z) := by
    funext t
    rw [← C.geod_zero_left, C.smul_geod]
  rw [he] at hS
  exact hS.unique hG

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem pt_fderiv_comp_inv (h : Q) (B : V) :
    (fderiv ℝ (fun x : V => h • x) (h⁻¹ • B)).comp (fderiv ℝ (fun x : V => h⁻¹ • x) B) =
      ContinuousLinearMap.id ℝ V := by
  have e : ((fun x : V => h • x) ∘ fun x => h⁻¹ • x) = id := funext fun x => smul_inv_smul h x
  rw [← fderiv_comp B (C.differentiable_act h _) (C.differentiable_act h⁻¹ B), e, fderiv_id]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_mul_P (A : V) :
    fderiv ℝ (fun x : V => C.sec A • x) 0 * fderiv ℝ (fun x : V => (C.sec A)⁻¹ • x) A = 1 := by
  have h := C.pt_fderiv_comp_inv (C.sec A) A
  rw [C.inv_sec_smul_self] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_P_mul (A : V) :
    fderiv ℝ (fun x : V => (C.sec A)⁻¹ • x) A * fderiv ℝ (fun x : V => C.sec A • x) 0 = 1 := by
  have h := C.pt_fderiv_comp_inv (C.sec A)⁻¹ 0
  rw [inv_inv, C.sec_smul_zero] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_P_eq (A : V) :
    fderiv ℝ (fun x : V => (C.sec A)⁻¹ • x) A =
      Ring.inverse (fderiv ℝ (fun x : V => C.sec A • x) 0) := by
  let u : (V →L[ℝ] V)ˣ := ⟨_, _, C.pt_mul_P A, C.pt_P_mul A⟩
  exact (Ring.inverse_unit u).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_M : Continuous fun A : V => fderiv ℝ (fun x : V => C.sec A • x) 0 := by
  refine continuous_clm_apply.2 fun z => ?_
  simp only [C.pt_fderiv_zero_apply, C.sec_smul_zero]
  have hD : Continuous (fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2)) :=
    C.contDiff_geod.continuous_fderiv (by simp)
  exact (hD.comp (continuous_id.prodMk (continuous_const.prodMk
    (C.continuous_smul.comp (C.continuous_sec.prodMk continuous_const))))).clm_apply
      continuous_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_R :
    Continuous fun A : V => Ring.inverse (fderiv ℝ (fun x : V => C.sec A • x) 0) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  let u : (V →L[ℝ] V)ˣ := ⟨_, _, C.pt_mul_P A₀, C.pt_P_mul A₀⟩
  exact ContinuousAt.comp (f := fun A : V => fderiv ℝ (fun x : V => C.sec A • x) 0) (x := A₀)
    (NormedRing.inverse_continuousAt u) C.pt_continuous_M.continuousAt

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_fderiv_inv_apply (g : Q) (A w : V) :
    fderiv ℝ (fun B : V => g⁻¹ • B) A w =
      fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2)
        (g⁻¹ • A, 0, g⁻¹ • (C.sec A • Ring.inverse (fderiv ℝ (fun x : V => C.sec A • x) 0) w))
        ((0 : V), (1 : ℝ), (0 : V)) := by
  have e : (fun B : V => g⁻¹ • B) =
      (fun B : V => (g⁻¹ * C.sec A) • B) ∘ fun B => (C.sec A)⁻¹ • B := by
    funext B
    simp only [Function.comp_apply, mul_smul, smul_inv_smul]
  rw [e, fderiv_comp A (C.differentiable_act _ _) (C.differentiable_act _ A),
    ContinuousLinearMap.comp_apply, C.inv_sec_smul_self, C.pt_fderiv_zero_apply, C.pt_P_eq,
    mul_smul, mul_smul, C.sec_smul_zero]

include C in
omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_fderiv_inv :
    Continuous fun q : Q × V => fderiv ℝ (fun B : V => q.1⁻¹ • B) q.2 := by
  refine continuous_clm_apply.2 fun w => ?_
  simp only [C.pt_fderiv_inv_apply]
  have hD : Continuous (fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2)) :=
    C.contDiff_geod.continuous_fderiv (by simp)
  have hi := C.pt_continuous_inv_smul
  have h2 : Continuous fun q : Q × V =>
      q.1⁻¹ • (C.sec q.2 • Ring.inverse (fderiv ℝ (fun x : V => C.sec q.2 • x) 0) w) :=
    hi.comp (continuous_fst.prodMk (C.continuous_smul.comp
      ((C.continuous_sec.comp continuous_snd).prodMk
        ((C.pt_continuous_R.comp continuous_snd).clm_apply continuous_const))))
  exact (hD.comp (hi.prodMk (continuous_const.prodMk h2))).clm_apply continuous_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_L_joint : Continuous fun q : Q × V => C.pt_L q.1 q.2 := by
  have h1 : Continuous fun q : Q × V => (C.frame (q.1⁻¹ • q.2) : V →L[ℝ] V) :=
    C.contDiff_frame.continuous.comp C.pt_continuous_inv_smul
  have h3 : Continuous fun q : Q × V => ((C.frame q.2).symm : V →L[ℝ] V) :=
    C.contDiff_frame_symm.continuous.comp continuous_snd
  exact h1.clm_comp (C.pt_continuous_fderiv_inv.clm_comp h3)

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_actRaw {u : V → Lam V} (hu : Continuous u) :
    Continuous fun q : Q × V => C.actRaw q.1 u q.2 := by
  simp only [C.pt_actRaw_eq]
  exact pt_continuous_trL.comp (C.pt_continuous_L_joint.prodMk (hu.comp C.pt_continuous_inv_smul))

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_actRaw_eq_zero {u : V → Lam V} {R : ℝ} (hR : tsupport u ⊆ Metric.closedBall 0 R)
    (g : Q) (A : V) (hA : ‖g • (0 : V)‖ + R < ‖A‖) : C.actRaw g u A = 0 := by
  have h1 := C.pt_norm_le g A
  have h2 : g⁻¹ • A ∉ tsupport u := by
    intro h
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  rw [C.pt_actRaw_eq, image_eq_zero_of_notMem_tsupport h2, pt_trL_zero]

theorem pt_eLpNorm_le_bound {p : ℝ≥0∞} {F : V → Lam V} (hF : AEStronglyMeasurable F C.vol)
    {K : Set V} (hsupp : Function.support F ⊆ K) {η : ℝ} (hb : ∀ A, ‖F A‖ ≤ η) :
    eLpNorm F p C.vol ≤ C.vol K ^ p.toReal⁻¹ * ENNReal.ofReal η := by
  calc eLpNorm F p C.vol = eLpNorm F p (C.vol.restrict K) :=
        (eLpNorm_restrict_eq_of_support_subset hF hsupp).symm
    _ ≤ C.vol.restrict K univ ^ p.toReal⁻¹ * ENNReal.ofReal η :=
        eLpNorm_le_of_ae_bound hF.restrict (Eventually.of_forall hb)
    _ = C.vol K ^ p.toReal⁻¹ * ENNReal.ofReal η := by rw [Measure.restrict_apply_univ]

theorem pt_ae_actAmb_test (ω : TForm V) (hω : ω.IsTest) (h : Q) :
    ((C.actAmb h (C.ambOf (C.frmT ω)) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.actRaw h (C.frmT ω) :=
  (C.pt_coe_actAmb h _).trans (C.pt_actRaw_congr h
    (C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable))

omit [MeasurableSpace V] [BorelSpace V] [Group Q] [MulAction Q V] in
theorem pt_unif_of_continuous {F : Q × V → Lam V} (hF : Continuous F) (g₀ : Q) {K : Set V}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g in 𝓝 g₀, ∀ A ∈ K, ‖F (g, A) - F (g₀, A)‖ < η := by
  have hc : Continuous fun z : Q × V => (g₀, z.2) := continuous_const.prodMk continuous_snd
  have h2 : Continuous fun z : Q × V => ‖F z - F (g₀, z.2)‖ := (hF.sub (hF.comp hc)).norm
  refine hK.eventually_forall_of_forall_eventually fun A _ => ?_
  have h3 := h2.tendsto (g₀, A)
  simp only [sub_self, norm_zero] at h3
  exact h3.eventually_lt_const hη

theorem pt_tendsto_test {s : ℝ} {p : ℝ≥0∞} (hs : 0 ≤ s) (ω : TForm V) (hω : ω.IsTest) (g₀ : Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 g₀, eLpNorm (fun A => wt s A •
      ((C.actAmb g (C.ambOf (C.frmT ω)) - C.actAmb g₀ (C.ambOf (C.frmT ω)) : C.Amb) :
        V → Lam V) A) p C.vol ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ :=
    (C.pt_isTest_hasCompactSupport ω hω).isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨K, hK⟩ : ∃ K : Set V, K = Metric.closedBall (0 : V) (‖g₀ • (0 : V)‖ + 1 + R) :=
    ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_closedBall _ _
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ≥0∞, c = C.vol K ^ (p.toReal⁻¹) := ⟨_, rfl⟩
  have hc : c ≠ ∞ := hc_def ▸
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hKc.measure_lt_top.ne
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε / (c.toReal + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hη_def]
    positivity
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ :=
    (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hU1 : ∀ᶠ g in 𝓝 g₀, ‖g • (0 : V)‖ < ‖g₀ • (0 : V)‖ + 1 :=
    (hcont.tendsto g₀).eventually_lt_const (lt_add_one _)
  filter_upwards [hU1, pt_unif_of_continuous (C.pt_continuous_actRaw (C.pt_isTest_continuous ω hω))
    g₀ hKc hη] with g hg1 hg2
  have hzero : ∀ h : Q, ‖h • (0 : V)‖ < ‖g₀ • (0 : V)‖ + 1 → ∀ A ∉ K,
      C.actRaw h (C.frmT ω) A = 0 := by
    intro h hh A hA
    refine C.pt_actRaw_eq_zero hR h A ?_
    rw [hK, Metric.mem_closedBall, dist_zero_right, not_le] at hA
    linarith
  have hum : AEStronglyMeasurable (C.frmT ω) C.vol :=
    (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)) C.vol :=
    (pt_continuous_wt s).aestronglyMeasurable.smul
      ((C.pt_aesm_actRaw g hum).sub (C.pt_aesm_actRaw g₀ hum))
  have hsupp : Function.support
      (fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)) ⊆ K := by
    intro A hA
    by_contra hAK
    apply hA
    simp only [hzero g hg1 A hAK, hzero g₀ (lt_add_one _) A hAK, sub_self, smul_zero]
  have hbound : ∀ A, ‖wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A)‖ ≤ η := by
    intro A
    by_cases hA : A ∈ K
    · rw [norm_smul, pt_norm_wt]
      have hw : wt s A ≤ 1 := by
        unfold wt
        rw [Real.exp_le_one_iff]
        have : 0 ≤ s * ‖A‖ := mul_nonneg hs (norm_nonneg _)
        linarith
      calc wt s A * ‖C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A‖ ≤ 1 * η :=
            mul_le_mul hw (hg2 A hA).le (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    · rw [hzero g hg1 A hA, hzero g₀ (lt_add_one _) A hA, sub_self, smul_zero, norm_zero]
      exact hη.le
  have hae : (fun A => wt s A •
      ((C.actAmb g (C.ambOf (C.frmT ω)) - C.actAmb g₀ (C.ambOf (C.frmT ω)) : C.Amb) :
        V → Lam V) A) =ᵐ[C.vol]
      fun A => wt s A • (C.actRaw g (C.frmT ω) A - C.actRaw g₀ (C.frmT ω) A) := by
    filter_upwards [AEEqFun.coeFn_sub (C.actAmb g (C.ambOf (C.frmT ω)))
      (C.actAmb g₀ (C.ambOf (C.frmT ω))), C.pt_ae_actAmb_test ω hω g,
      C.pt_ae_actAmb_test ω hω g₀] with A h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2]
  rw [eLpNorm_congr_ae hae]
  refine (C.pt_eLpNorm_le_bound hmeas hsupp hbound).trans ?_
  rw [← hc_def, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [hη_def, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := c)]

end Chart

theorem pt_continuous_of_dense {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    (T : X → E → E) (hlin : ∀ g x y, T g (x - y) = T g x - T g y) (S : Set E) (hS : Dense S)
    (hT : ∀ x ∈ S, ∀ g₀ : X, ∀ ε > 0, ∀ᶠ g in 𝓝 g₀, ‖T g x - T g₀ x‖ < ε)
    (hb : ∀ g₀ : X, ∃ M > 0, ∀ᶠ g in 𝓝 g₀, ∀ x, ‖T g x‖ ≤ M * ‖x‖) (f : E) :
    Continuous fun g => T g f := by
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM, hMb⟩ := hb g₀
  obtain ⟨φ, hφ1, hφS⟩ := Metric.dense_iff.1 hS f (ε / (3 * M)) (by positivity)
  rw [Metric.mem_ball] at hφ1
  have hg0 := hMb.self_of_nhds
  filter_upwards [hMb, hT φ hφS g₀ (ε / 3) (by positivity)] with g hg1 hg2
  have h1 := hg1 (f - φ)
  have h2 := hg0 (φ - f)
  rw [hlin] at h1 h2
  have h3 : ‖f - φ‖ < ε / (3 * M) := by
    rw [← dist_eq_norm, _root_.dist_comm]
    exact hφ1
  have h4 : ‖φ - f‖ < ε / (3 * M) := by
    rw [← dist_eq_norm]
    exact hφ1
  have h5 : M * (ε / (3 * M)) = ε / 3 := by
    field_simp
  have h6 : M * ‖f - φ‖ < ε / 3 := lt_of_lt_of_eq (mul_lt_mul_of_pos_left h3 hM) h5
  have h7 : M * ‖φ - f‖ < ε / 3 := lt_of_lt_of_eq (mul_lt_mul_of_pos_left h4 hM) h5
  calc Dist.dist (T g f) (T g₀ f)
      ≤ Dist.dist (T g f) (T g φ) + Dist.dist (T g φ) (T g₀ φ) + Dist.dist (T g₀ φ) (T g₀ f) :=
        dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      linarith

end Bost.Lafforgue

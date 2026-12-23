module

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

namespace Bost.LieQuotient.PeterWeyl

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

noncomputable def kerFun (ψ : C(K, ℝ)) : C(K, C(K, ℝ)) :=
  ContinuousMap.curry ⟨fun p : K × K => ψ (p.2⁻¹ * p.1), by fun_prop⟩

theorem kerFun_apply (ψ : C(K, ℝ)) (x y : K) : kerFun ψ x y = ψ (y⁻¹ * x) := rfl

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  (ψ : C(K, ℝ))

noncomputable def kerVec (x : K) : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (kerFun ψ x)

theorem continuous_kerVec : Continuous (kerVec μ ψ) :=
  (ContinuousMap.toLp 2 μ ℝ).continuous.comp (kerFun ψ).continuous

theorem inner_kerVec (x : K) (u : Lp ℝ 2 μ) :
    ⟪kerVec μ ψ x, u⟫_ℝ = ∫ y, ψ (y⁻¹ * x) * u y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (kerFun ψ x)] with y hy
  rw [Real.inner_apply, kerVec, hy, kerFun_apply]

theorem exists_norm_kerVec_le : ∃ M, 0 ≤ M ∧ ∀ x, ‖kerVec μ ψ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_kerVec μ ψ)).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun x => (hM _ ⟨x, rfl⟩).trans (le_max_left _ _)⟩

noncomputable def convAux : Lp ℝ 2 μ →L[ℝ] (K →ᵇ ℝ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => ⟪kerVec μ ψ x, u⟫_ℝ, (continuous_kerVec μ ψ).inner continuous_const⟩
      map_add' := fun u v => by ext x; simp [inner_add_right]
      map_smul' := fun c u => by ext x; simp [inner_smul_right] }
    (by
      obtain ⟨M, hM0, hM⟩ := exists_norm_kerVec_le μ ψ
      refine ⟨M, fun u => ?_⟩
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)))

theorem convAux_apply (u : Lp ℝ 2 μ) (x : K) : convAux μ ψ u x = ⟪kerVec μ ψ x, u⟫_ℝ := rfl

noncomputable def convOp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℝ).comp (convAux μ ψ)

theorem coeFn_convOp (u : Lp ℝ 2 μ) : convOp μ ψ u =ᵐ[μ] fun x => ⟪kerVec μ ψ x, u⟫_ℝ :=
  BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (convAux μ ψ u)

theorem isCompactOperator_convOp : IsCompactOperator (convOp μ ψ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_kerVec_le μ ψ
  set A := convAux μ ψ '' Metric.closedBall (0 : Lp ℝ 2 μ) 1
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro f x ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, convAux_apply]
      rw [mem_closedBall_zero_iff] at hu
      calc ‖⟪kerVec μ ψ x, u⟫_ℝ‖ ≤ ‖kerVec μ ψ x‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ M * 1 := mul_le_mul (hM x) hu (norm_nonneg _) hM0
        _ = M := mul_one M
    · intro x₀
      refine Metric.equicontinuousAt_of_continuity_modulus
        (fun x => dist (kerVec μ ψ x₀) (kerVec μ ψ x)) ?_ _ (Eventually.of_forall fun x f => ?_)
      · have : Tendsto (fun x => dist (kerVec μ ψ x₀) (kerVec μ ψ x)) (𝓝 x₀)
            (𝓝 (dist (kerVec μ ψ x₀) (kerVec μ ψ x₀))) :=
          tendsto_const_nhds.dist ((continuous_kerVec μ ψ).tendsto x₀)
        simpa using this
      · obtain ⟨_, ⟨u, hu, rfl⟩⟩ := f
        rw [mem_closedBall_zero_iff] at hu
        change dist ⟪kerVec μ ψ x₀, u⟫_ℝ ⟪kerVec μ ψ x, u⟫_ℝ ≤ _
        rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm]
        calc |⟪kerVec μ ψ x₀ - kerVec μ ψ x, u⟫_ℝ| ≤ ‖kerVec μ ψ x₀ - kerVec μ ψ x‖ * ‖u‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖kerVec μ ψ x₀ - kerVec μ ψ x‖ * 1 := by gcongr
          _ = _ := mul_one _
  refine ⟨BoundedContinuousFunction.toLp 2 μ ℝ '' closure A,
    hA.image (BoundedContinuousFunction.toLp 2 μ ℝ).continuous, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Lp ℝ 2 μ) one_pos] with u hu
  exact ⟨convAux μ ψ u, subset_closure ⟨u, hu, rfl⟩, rfl⟩

theorem inner_convOp (u v : Lp ℝ 2 μ) :
    ⟪convOp μ ψ u, v⟫_ℝ = ∫ x, ∫ y, ψ (y⁻¹ * x) * (v x * u y) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun x => ⟪kerVec μ ψ x, u⟫_ℝ * v x) ?_).trans ?_
  · filter_upwards [coeFn_convOp μ ψ u] with x hx
    rw [Real.inner_apply, hx]
  · congr 1
    ext x
    rw [inner_kerVec, ← integral_mul_const]
    congr 1
    ext y
    ring

theorem convOp_isSymmetric [SecondCountableTopology K] (hψ : ∀ z, ψ z⁻¹ = ψ z) :
    (convOp μ ψ : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric := by
  intro u v
  change ⟪convOp μ ψ u, v⟫_ℝ = ⟪u, convOp μ ψ v⟫_ℝ
  rw [real_inner_comm (convOp μ ψ v) u, inner_convOp, inner_convOp]
  have hu : Integrable u μ := (Lp.memLp u).integrable (by norm_num)
  have hv : Integrable v μ := (Lp.memLp v).integrable (by norm_num)
  have hint : Integrable (Function.uncurry fun x y => ψ (y⁻¹ * x) * (v x * u y)) (μ.prod μ) := by
    have h2 : Integrable (fun z : K × K => v z.1 * u z.2) (μ.prod μ) := hv.mul_prod hu
    have hm : Continuous (fun z : K × K => ψ (z.2⁻¹ * z.1)) := by fun_prop
    exact h2.bdd_mul (c := ‖ψ‖) hm.aestronglyMeasurable
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm _)
  rw [integral_integral_swap hint]
  congr 1
  ext a
  congr 1
  ext b
  rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by group, hψ]
  ring

variable [μ.IsMulLeftInvariant]

theorem inner_kerVec_smul (h x : K) (u : Lp ℝ 2 μ) :
    ⟪kerVec μ ψ x, DomMulAct.mk h • u⟫_ℝ = ⟪kerVec μ ψ (h * x), u⟫_ℝ := by
  rw [inner_kerVec, inner_kerVec]
  have : (fun y => ψ (y⁻¹ * x) * (DomMulAct.mk h • u : Lp ℝ 2 μ) y) =ᵐ[μ]
      fun y => ψ (y⁻¹ * x) * u (h * y) := by
    filter_upwards [DomMulAct.smul_Lp_ae_eq (DomMulAct.mk h) u] with y hy
    rw [hy]
    simp [smul_eq_mul]
  rw [integral_congr_ae this, ← integral_mul_left_eq_self _ h⁻¹]
  congr 1
  ext z
  simp [mul_assoc]

theorem coeFn_smul_convOp (h : K) (u : Lp ℝ 2 μ) :
    (DomMulAct.mk h • convOp μ ψ u : Lp ℝ 2 μ) =ᵐ[μ] fun x => ⟪kerVec μ ψ (h * x), u⟫_ℝ := by
  refine (DomMulAct.smul_Lp_ae_eq _ _).trans ?_
  have := (measurePreserving_mul_left μ h).quasiMeasurePreserving.ae_eq_comp (coeFn_convOp μ ψ u)
  filter_upwards [this] with x hx
  simpa [smul_eq_mul] using hx

theorem convOp_smul (h : K) (u : Lp ℝ 2 μ) :
    convOp μ ψ (DomMulAct.mk h • u) = DomMulAct.mk h • convOp μ ψ u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_convOp μ ψ (DomMulAct.mk h • u), coeFn_smul_convOp μ ψ h u] with x h1 h2
  rw [h1, h2, inner_kerVec_smul]

theorem smul_convOp_ne [μ.IsOpenPosMeasure] (hψs : ∀ z, ψ z⁻¹ = ψ z) (hψ1 : ψ 1 ≠ 0) {h : K}
    (hh : ∀ y, ψ y ≠ 0 → ψ (y⁻¹ * h) ≠ 0 → False) :
    DomMulAct.mk h • convOp μ ψ (ContinuousMap.toLp 2 μ ℝ ψ) ≠
      convOp μ ψ (ContinuousMap.toLp 2 μ ℝ ψ) := by
  set w := ContinuousMap.toLp 2 μ ℝ ψ
  intro heq
  have hc : Continuous fun x => ⟪kerVec μ ψ x, w⟫_ℝ :=
    (continuous_kerVec μ ψ).inner continuous_const
  have hae : (fun x => ⟪kerVec μ ψ (h * x), w⟫_ℝ) =ᵐ[μ] fun x => ⟪kerVec μ ψ x, w⟫_ℝ := by
    have := coeFn_smul_convOp μ ψ h w
    rw [heq] at this
    exact this.symm.trans (coeFn_convOp μ ψ w)
  have hfun := (Continuous.ae_eq_iff_eq μ (hc.comp (f := fun x => h * x) (by fun_prop)) hc).1 hae
  have h1 := congr_fun hfun 1
  simp only [Function.comp_apply, mul_one] at h1
  have hw : ∀ x, ⟪kerVec μ ψ x, w⟫_ℝ = ∫ y, ψ (y⁻¹ * x) * ψ y ∂μ := by
    intro x
    rw [inner_kerVec]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ψ] with y hy
    rw [hy]
  rw [hw, hw] at h1
  have hzero : ∫ y, ψ (y⁻¹ * h) * ψ y ∂μ = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_contra hne
    exact hh y (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne)
  have hpos : 0 < ∫ y, ψ (y⁻¹ * 1) * ψ y ∂μ := by
    have : (fun y => ψ (y⁻¹ * 1) * ψ y) = fun y => ψ y ^ 2 := by
      ext y
      rw [mul_one, hψs, sq]
    rw [this]
    have hcont : Continuous fun y => ψ y ^ 2 := by fun_prop
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (isClosed_tsupport _).isCompact
      (fun y => sq_nonneg _) (pow_ne_zero 2 hψ1)
  linarith

end Bost.LieQuotient.PeterWeyl

module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarRankOneKernel
public import Bost.LocallyCompact.HaarApproximateIdentity
public import Bost.LocallyCompact.HaarCompactDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Pointwise ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact


variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] {β : IsometricAction 𝕜 G B}
    {L : ContinuousLength G} {E : BanachPair 𝕜 B} (U : WeightedBanachPairAction L E β.toMonoidHom)
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]

local instance compactApproxReal : NormedSpace ℝ ↥E.compactOperators := NormedSpace.restrictScalars ℝ 𝕜 _

local instance (priority := high) compactApproxSMul : SMul ℝ ↥E.compactOperators :=
  (compactApproxReal (E := E)).toModule.toDistribMulAction.toDistribSMul.toSMul

omit [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] [NormedSpace ℝ E.Right]
    [IsScalarTower ℝ 𝕜 E.Right] in
private theorem compactApprox_smul (r : ℝ) (u : ↥E.compactOperators) :
    r • u = algebraMap ℝ 𝕜 r • u := rfl

local instance compactApproxContinuousSMul : ContinuousSMul ℝ ↥E.compactOperators :=
  ⟨by simp only [compactApprox_smul]; exact ((algebraMap_isometry ℝ 𝕜).continuous.comp continuous_fst).smul continuous_snd⟩

private theorem real_smul_rankOne (r s : ℝ) (x : E.Right) (y : E.Left) :
    E.rankOneCLM (r • x) (s • y) = algebraMap ℝ 𝕜 (r * s) • E.rankOneCLM x y := by
  rw [← algebraMap_smul 𝕜 r x, ← algebraMap_smul 𝕜 s y]
  simp only [map_smul, _root_.smul_apply, smul_smul, ← map_mul, mul_comm s r]

variable [CompleteSpace E.compactOperators]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ] (M : ContinuousLength G)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ

attribute [local instance] compactCoefficientGroup compactCoefficientSpace
  compactHaarSemiNormedGroup compactHaarAddCommMonoid compactHaarAddMonoid

local instance compactApproxHaarNormedSpaceReal : NormedSpace ℝ (Lp E.compactOperators 1 μ) :=
  Lp.instNormedSpace

local instance compactApproxHaarModuleReal : Module ℝ (Lp E.compactOperators 1 μ) :=
  (compactApproxHaarNormedSpaceReal (E := E) (μ := μ)).toModule

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [SFinite μ] in
theorem integrable_smul_const_of_hasCompactSupport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {f : G → ℝ} (hf : Continuous f) (hfK : HasCompactSupport f) :
    Integrable (fun g => f g • v) μ :=
  (hf.smul continuous_const).integrable_of_hasCompactSupport (hfK.smul_right (f' := fun _ => v))

def scalarHaarL1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {f : G → ℝ} (hf : Continuous f) (hfK : HasCompactSupport f) : Lp V 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_smul_const_of_hasCompactSupport μ v hf hfK)).toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [SFinite μ] in
private theorem scalarHaarL1_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {f : G → ℝ} (hf : Continuous f) (hfK : HasCompactSupport f) :
    scalarHaarL1 μ v hf hfK =ᵐ[μ] fun g => f g • v := MemLp.coeFn_toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] [CompleteSpace ↥E.compactOperators] in
private theorem weight_inv_action_cancel (g h : G) (x : E.Left) :
    U.leftAction.action h (U.leftAction.action (g⁻¹*h)⁻¹ x) = U.leftAction.action g x := by
  change (U.leftAction.action h * U.leftAction.action (g⁻¹*h)⁻¹) x = _
  rw [← map_mul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem exists_haarRankOneKernel_close (x : E.Right) (y : E.Left) {f : G → ℝ}
    (hf : Continuous f) (hfK : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Lp E.Right 1 μ) (b : Lp E.Left 1 μ),
      ‖haarRankOneConvolution U μ M a b - scalarHaarL1 μ (E.rankOneCLM x y) hf hfK‖ ≤ ε := by
  let V (g : G × G) : E.compactOperators :=
    (haarWeightRatio M g.1 (g.1⁻¹*g.2) * L.weight g.2 / L.weight (g.1⁻¹*g.2) * f (g.1⁻¹*g.2)) •
      E.rankOneCLM x (U.leftAction.action g.1 y)
  have hV : Continuous V := by
    have hw := Real.continuous_exp.comp L.continuous_toFun
    have ht : Continuous fun z : G × G => z.1⁻¹*z.2 := continuous_fst.inv.mul continuous_snd
    have hr := (continuous_haarWeightRatio M).comp (continuous_fst.prodMk ht)
    exact (((hr.mul (hw.comp continuous_snd)).div (hw.comp ht) (fun _ => (Real.exp_pos _).ne')).mul
      (hf.comp ht)).smul ((E.rankOneCLM x).continuous.comp ((U.leftAction.continuous_orbit y).comp continuous_fst))
  have hv1 (t : G) : V (1,t) = f t • E.rankOneCLM x y := by
    have hW : M.weight 1 = 1 := by rw [ContinuousLength.weight, M.one, Real.exp_zero]
    simp only [V, inv_one, one_mul, haarWeightRatio, hW, div_self (show M.weight t ≠ 0 from (Real.exp_pos _).ne'),
      div_self (show L.weight t ≠ 0 from (Real.exp_pos _).ne'), map_one]
    rfl
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  have hS (g : G) (hg : g ∈ K) (t : G) (ht : t ∉ K * tsupport f) : V (g,t) = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := f) (fun hs => ht ⟨g,hg,g⁻¹*t,hs,mul_inv_cancel_left g t⟩)
    simp [V, h, compactApprox_smul]
  obtain ⟨p, hpK, _, _, _, hp⟩ := exists_haarAverage_close μ V hV hK hKn (hK.mul hfK) hS hε
  let a' (g : G) := (L.weight g ^ 2 * p g) • x
  let b' (g : G) := (L.weight g * f g) • U.leftAction.action g⁻¹ y
  have ha : Integrable a' μ := by
    have hc : Continuous a' := (((Real.continuous_exp.comp L.continuous_toFun).pow 2).mul p.continuous).smul continuous_const
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hpK isClosed_closure (fun g hg => by simp [a', image_eq_zero_of_notMem_tsupport hg]))
  have hb : Integrable b' μ := by
    have hc : Continuous b' := ((Real.continuous_exp.comp L.continuous_toFun).mul hf).smul
      ((U.leftAction.continuous_orbit y).comp continuous_inv)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hfK isClosed_closure (fun g hg => by simp [b', image_eq_zero_of_notMem_tsupport hg]))
  let a := (memLp_one_iff_integrable.mpr ha).toLp a'
  let b := (memLp_one_iff_integrable.mpr hb).toLp b'
  let C := haarRankOneKernel U
  refine ⟨a,b,?_⟩
  rw [L1.norm_eq_integral_norm]
  have hC := (haarRankOneConvolution_ae U μ M a b).trans
    (haarWeightedBilinear_congr μ M C.eval (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr ha))
      (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hb)))
  have hpt (t : G) : haarWeightedBilinear μ M C.eval a' b' t = ∫ g, p g • V (g,t) ∂μ := by
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    have he : g*(g⁻¹*t) = t := mul_inv_cancel_left g t
    have hs (q : G) (c : ℝ) (z : E.Left) : U.leftAction.action q (c • z) = c • U.leftAction.action q z :=
      LinearMapClass.map_smul_of_tower (U.leftAction.action q).toContinuousLinearMap c z
    have hweight : haarWeightRatio M g (g⁻¹*t) * (lowerGrowth L g * lowerGrowth L (g⁻¹*t) * L.weight t *
        (L.weight g ^ 2 * p g * (L.weight (g⁻¹*t) * f (g⁻¹*t)))) =
        p g * (haarWeightRatio M g (g⁻¹*t) * L.weight t / L.weight (g⁻¹*t) * f (g⁻¹*t)) := by
      simp only [lowerGrowth, ContinuousLength.weight]
      field_simp
    simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, C, haarRankOneKernel_apply, he, a', b', hs,
      weight_inv_action_cancel, V, real_smul_rankOne, compactApprox_smul, smul_smul, ← map_mul, hweight]
  have hdist : (∫ h, ‖(haarRankOneConvolution U μ M a b - scalarHaarL1 μ (E.rankOneCLM x y) hf hfK) h‖ ∂μ) =
      ∫ h, ‖(∫ g, p g • V (g,h) ∂μ) - V (1,h)‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (haarRankOneConvolution U μ M a b) (scalarHaarL1 μ (E.rankOneCLM x y) hf hfK),
      hC, scalarHaarL1_ae μ (E.rankOneCLM x y) hf hfK] with h hh hc hd
    have hleft := hc.trans (hpt h)
    have hright := hd.trans (hv1 h).symm
    exact congrArg (fun u : E.compactOperators => ‖u‖)
      (hh.trans (congrArg₂ (fun u v : E.compactOperators => u - v) hleft hright))
  exact hdist.le.trans hp

section CompactDescent

variable [β.StronglyContinuous] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
   

omit [SFinite μ] in
private theorem dense_compactlySupportedScalarL1 : Dense {a : Lp ℝ 1 μ | ∃ (f : G → ℝ) (hf : Integrable f μ),
    Continuous f ∧ HasCompactSupport f ∧ a = (memLp_one_iff_integrable.mpr hf).toLp f} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hfK, hf, hfc, hfi⟩ := (L1.integrable_coeFn a).exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let b := (memLp_one_iff_integrable.mpr hfi).toLp f
  refine ⟨b, ⟨f,hfi,hfc,hfK,rfl⟩, ?_⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have he : (∫ g, ‖(a - b) g‖ ∂μ) = ∫ g, ‖a g - f g‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b, MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hfi)] with g h₁ h₂
    rw [h₁, Pi.sub_apply, h₂]
  exact he.le.trans_lt (hf.trans_lt (half_lt_self hε))

private def scalarCoefficients {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    Lp ℝ 1 μ →L[ℝ] Lp V 1 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 1 μ

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [SFinite μ] in
private theorem scalarCoefficients_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (p : Lp ℝ 1 μ) : scalarCoefficients μ v p =ᵐ[μ] fun g => p g • v :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp' p

private theorem scalarHaarL1_rank_compact (x : E.Right) (y : E.Left) {g : G → ℝ}
    (hgc : Continuous g) (hgK : HasCompactSupport g) :
    haarCompactConvolution U μ M (scalarHaarL1 μ (E.rankOneCLM x y) hgc hgK) ∈
      (haarDescendedBanachPair β μ M E).compactOperators := by
  let J := haarDescendedBanachPair β μ M E
  let D := haarCompactConvolution U μ M
  change scalarHaarL1 μ (E.rankOneCLM x y) hgc hgK ∈ D ⁻¹' (J.compactOperators : Set J.Operator)
  rw [← (J.isClosed_compactOperators.preimage D.continuous).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,b,h⟩ := exists_haarRankOneKernel_close U μ M x y hgc hgK (half_pos hε)
  refine ⟨haarRankOneConvolution U μ M a b, ?_, ?_⟩
  · change haarCompactConvolution U μ M (haarRankOneConvolution U μ M a b) ∈ J.compactOperators
    rw [haarCompactConvolution_rankOne]
    exact J.rankOne_mem_compact _ _
  · rw [dist_comm, dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [SFinite μ] in
private theorem scalarCoefficients_eq_scalarHaarL1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {g : G → ℝ} (hgi : Integrable g μ) (hgc : Continuous g) (hgK : HasCompactSupport g) :
    scalarCoefficients μ v ((memLp_one_iff_integrable.mpr hgi).toLp g) = scalarHaarL1 μ v hgc hgK := by
  let p := (memLp_one_iff_integrable.mpr hgi).toLp g
  apply Lp.ext
  filter_upwards [scalarCoefficients_ae μ v p, MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hgi),
    scalarHaarL1_ae μ v hgc hgK] with t h₁ h₂ h₃
  exact h₁.trans ((congrArg (fun r : ℝ => r • v) h₂).trans h₃.symm)

private theorem scalarRankCoefficients_compact (x : E.Right) (y : E.Left) (f : Lp ℝ 1 μ) :
    haarCompactConvolution U μ M ((scalarCoefficients μ (E.rankOneCLM x y)).toLinearMap.toFun f) ∈
      (haarDescendedBanachPair β μ M E).compactOperators := by
  let J := haarDescendedBanachPair β μ M E
  let D := haarCompactConvolution U μ M
  let C := scalarCoefficients μ (E.rankOneCLM x y)
  have hclosed : IsClosed ((D ∘ C) ⁻¹' (J.compactOperators : Set J.Operator)) :=
    J.isClosed_compactOperators.preimage (D.continuous.comp C.continuous)
  apply closure_minimal _ hclosed (dense_compactlySupportedScalarL1 μ f)
  rintro _ ⟨g, hgi, hgc, hgK, rfl⟩
  change D (C ((memLp_one_iff_integrable.mpr hgi).toLp g)) ∈ J.compactOperators
  rw [show C ((memLp_one_iff_integrable.mpr hgi).toLp g) = scalarHaarL1 μ (E.rankOneCLM x y) hgc hgK
    from scalarCoefficients_eq_scalarHaarL1 μ _ hgi hgc hgK]
  exact scalarHaarL1_rank_compact U μ M x y hgc hgK

theorem haarCompactConvolution_mem_compact (f : Lp E.compactOperators 1 μ) :
    haarCompactConvolution U μ M f ∈ (haarDescendedBanachPair β μ M E).compactOperators := by
  apply haarCompactConvolution_mem_compact_of_rankOneIndicators U μ M _ f
  intro x y S hS hμ
  have he : scalarCoefficients μ (E.rankOneCLM x y) (indicatorConstLp 1 hS hμ (1 : ℝ)) =
      indicatorConstLp 1 hS hμ ⟨E.rankOne x y, E.rankOne_mem_compact x y⟩ := by
    apply Lp.ext
    filter_upwards [scalarCoefficients_ae μ (E.rankOneCLM x y) (indicatorConstLp 1 hS hμ (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hμ) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hμ)
        (c := (⟨E.rankOne x y, E.rankOne_mem_compact x y⟩ : E.compactOperators))] with t ht h₁ h₂
    rw [ht, h₁, h₂]
    by_cases h : t ∈ S
    · simpa only [Set.indicator_of_mem h, compactApprox_smul, map_one, one_smul] using
        Subtype.ext (E.rankOneCLM_val x y)
    · simp [h, compactApprox_smul]
  rw [← he]
  exact scalarRankCoefficients_compact U μ M x y _

end CompactDescent

end Bost.LocallyCompact

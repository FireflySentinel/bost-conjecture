module

public import Bost.Lafforgue.Poincare.EquivariantDualConv
public import Bost.Lafforgue.Poincare.EquivariantSmoothConvLimit

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem normalizedConv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : ContDiffBump (0:V)) {f : V → E} (hf : Continuous f) {D : ℝ} (_hD : 0 ≤ D)
    (h : ∀ x, ‖f x‖ ≤ D) (x : V) :
    ‖(φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f) x‖ ≤ D := by
  change ‖∫ z, φ.normed (volume : Measure V) z • f (x-z) ∂volume‖ ≤ _
  have hi : Integrable (fun z => φ.normed (volume : Measure V) z • f (x-z)) volume := (φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (hf.locallyIntegrable (μ := (volume : Measure V))) x
  calc _ ≤ ∫ z, ‖φ.normed (volume : Measure V) z • f (x-z)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ z, φ.normed (volume : Measure V) z * D ∂volume :=
      integral_mono hi.norm ((φ.integrable_normed (μ := (volume : Measure V))).mul_const D) (fun z => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed z)]
        exact mul_le_mul_of_nonneg_left (h _) (φ.nonneg_normed z))
    _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualConvInput_eventually_eq {b : V → Lam V} (hb : HasCompactSupport b) :
    ∀ᶠ n : ℕ in atTop, C.dualConvInput (GraphCutoff.cut ((n:ℝ)+1)) b = C.dualConvInput (fun _ => 1) b := by
  obtain ⟨R,hR⟩ := hb.isCompact.isBounded.subset_closedBall (0:V)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with n hn
  funext x
  by_cases h : x ∈ tsupport b
  · have hx : ‖x‖ ≤ (n:ℝ)+1 := by linarith [mem_closedBall_zero_iff.1 (hR h),show (N:ℝ) ≤ n by exact_mod_cast hn]
    rw [dualConvInput,dualConvInput,GraphCutoff.cut_eq_one (by positivity) hx]
  · have hz := image_eq_zero_of_notMem_tsupport h
    rw [dualConvInput,dualConvInput,hz,map_zero,smul_zero,smul_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualConvInput_bound {b : V → Lam V} (hb : Continuous b) (hbc : HasCompactSupport b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : V → ℝ), (∀ x, |m x| ≤ 1) → ∀ x, ‖C.dualConvInput m b x‖ ≤ D := by
  let u := C.dualConvInput (fun _ => 1) b
  have hu := C.dualConvInput_continuous (m := fun _ => 1) continuous_const hb
  have huc : HasCompactSupport u := hbc.mono fun x hx h => by
    apply hx
    simp [u,dualConvInput,h]
  obtain ⟨D,hD⟩ := hu.bounded_above_of_compact_support huc
  refine ⟨|D|,abs_nonneg _,fun m hm x => ?_⟩
  have he : C.dualConvInput m b x = m x • u x := by
    simp only [u,dualConvInput,smul_smul,mul_comm,one_mul]
  rw [he,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hm x)).trans ((hD x).trans (le_abs_self _))

theorem cutConvDualRaw_zero_radius {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {b : V → Lam V} (hb : Continuous b) {R : ℝ} (hb0 : ∀ x, R < ‖x‖ → b x = 0)
    {y : V} (hy : R+φ.rOut < ‖y‖) : C.cutConvDualRaw m φ b y = 0 := by
  rw [C.cutConvDualRaw_eq_conv hm φ hb]
  have he : (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput m b) y = 0 := by
    change (∫ z, φ.normed (volume : Measure V) z • C.dualConvInput m b (y-z) ∂volume) = _
    have h (z : V) : φ.normed (volume : Measure V) z • C.dualConvInput m b (y-z) = 0 := by
      by_cases hz : φ.normed (volume : Measure V) z = 0
      · rw [hz,zero_smul]
      · have hz' : z ∈ Metric.ball (0:V) φ.rOut := by rw [← φ.support_normed_eq (μ := (volume : Measure V))]; exact hz
        have hnorm := norm_sub_norm_le y z
        have hrad : R < ‖y-z‖ := by linarith [mem_ball_zero_iff.1 hz']
        rw [dualConvInput,hb0 _ hrad,map_zero,smul_zero,smul_zero]
    rw [show (fun z => φ.normed (volume : Measure V) z • C.dualConvInput m b (y-z)) = 0 from funext h]
    exact integral_zero _ _
  rw [he,map_zero,smul_zero]

theorem cutConvDualRaw_tendsto {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0)) {b : V → Lam V}
    (hb : Continuous b) (hbc : HasCompactSupport b) (y : V) :
    Tendsto (fun n : ℕ => C.cutConvDualRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) b y) atTop (𝓝 (b y)) := by
  let u := C.dualConvInput (fun _ => 1) b
  have hu := C.dualConvInput_continuous (m := fun _ => 1) continuous_const hb
  let L := Lam.bilTranspose (C.frameTransport 0 y)
  have hp := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure V)) hφ hu y
  have h := ((L.continuous.tendsto (u y)).comp hp).const_smul (C.volumeDensity y)⁻¹
  have he : (C.volumeDensity y)⁻¹ • L (u y) = b y := by
    change (C.volumeDensity y)⁻¹ • L ((C.volumeDensity y*1) • Lam.bilTranspose (C.frameTransport y 0) (b y)) = _
    rw [map_smul_of_tower,mul_one,smul_smul,inv_mul_cancel₀ (C.volumeDensity_pos y).ne',one_smul]
    change ((Lam.bilTranspose (C.frameTransport 0 y)).comp (Lam.bilTranspose (C.frameTransport y 0))) (b y) = _
    rw [← Lam.bilTranspose_comp,C.frameTransport_comp]
    have hT : C.frameTransport y y = ContinuousLinearMap.id ℂ (Lam V) := ContinuousLinearMap.ext (C.frameTransport_self y)
    rw [hT,Lam.bilTranspose_id]
    rfl
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [C.dualConvInput_eventually_eq hbc] with n hn
  rw [C.cutConvDualRaw_eq_conv (GraphCutoff.contDiff_cut _).continuous _ hb,hn]
  rfl

theorem cutConvDualRaw_test_tendsto {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {φ : ℕ → ContDiffBump (0:V)} (hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0))
    (hφ1 : ∀ n, (φ n).rOut ≤ 1) {b : V → Lam V} (hb : Continuous b) (hbc : HasCompactSupport b) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => wt s x • (C.cutConvDualRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) b x-b x)) p C.vol)
      atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hbc.isCompact.isBounded.subset_closedBall (0:V)
  let K := Metric.closedBall (0:V) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨D,hD,hDb⟩ := C.dualConvInput_bound hb hbc
  let L := fun y : V => (((C.volumeDensity y)⁻¹ : ℝ) : ℂ) • Lam.bilTranspose (C.frameTransport 0 y)
  have hL : Continuous L := (Complex.continuous_ofReal.comp (C.continuous_absDet.inv₀ (fun y => (C.volumeDensity_pos y).ne'))).smul
    (Lam.bilTransposeCLM.continuous.comp (C.frameTransport_continuous.comp (continuous_const.prodMk continuous_id)))
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ (Lam V)
  have hLa : Continuous (fun q : V × Lam V => L q.1 q.2) := (hL.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨A,hA'⟩ := (hK.prod (isCompact_closedBall (0:Lam V) 1)).exists_bound_of_continuousOn hLa.continuousOn
  have hA (x : V) (hx : x ∈ K) : ‖L x‖ ≤ |A| := by
    refine opNorm_le_of_unit_norm (abs_nonneg A) fun v hv => ?_
    exact (hA' (x,v) ⟨hx,mem_closedBall_zero_iff.2 hv.le⟩).trans (le_abs_self _)
  obtain ⟨B,hB⟩ := hb.bounded_above_of_compact_support hbc
  let M := |A| * D + |B|
  let G : V → ℝ := K.indicator (fun _ => Real.exp (|s| * |R+1|)*M)
  have hG : MemLp G p C.vol := memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (Or.inr (hK.measure_lt_top.ne))
  have hb0 (x : V) (hx : R < ‖x‖) : b x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx.not_ge (mem_closedBall_zero_iff.1 (hR hx'))
  apply GraphCutoff.tendsto_eLpNorm_of_dominated hp0 hpt hG
  · intro n
    exact ((sch_continuous_wt s).smul ((C.cutConvDualRaw_smooth (GraphCutoff.contDiff_cut _).continuous _ hb).continuous.sub hb)).aestronglyMeasurable
  · intro n x
    by_cases hx : x ∈ K
    · have hconv : ‖C.cutConvDualRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) b x‖ ≤ |A| * D := by
        rw [C.cutConvDualRaw_eq_conv (GraphCutoff.contDiff_cut _).continuous _ hb]
        rw [← Complex.coe_smul]
        change ‖L x (((φ n).normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput (GraphCutoff.cut ((n:ℝ)+1)) b) x)‖ ≤ _
        refine ((L x).le_opNorm _).trans (mul_le_mul (hA x hx) ?_ (norm_nonneg _) (abs_nonneg _))
        apply normalizedConv_norm_le _ (C.dualConvInput_continuous (GraphCutoff.contDiff_cut _).continuous hb) hD
        exact hDb _ fun y => (abs_of_nonneg (GraphCutoff.cut_nonneg _ y)).le.trans (GraphCutoff.cut_le_one _ y)
      rw [show G x = _ from Set.indicator_of_mem hx _,Real.norm_of_nonneg (by dsimp [M]; positivity),norm_smul,
        Real.norm_of_nonneg (show 0 ≤ wt s x from (Real.exp_pos _).le)]
      have hw : wt s x ≤ Real.exp (|s| * |R+1|) := by
        apply Real.exp_le_exp.2
        calc _ ≤ |s| * ‖x‖ := by rw [← neg_mul,← abs_neg s]; exact mul_le_mul_of_nonneg_right (le_abs_self (-s)) (norm_nonneg x)
          _ ≤ _ := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hx).trans (le_abs_self _)) (abs_nonneg _)
      exact mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add hconv ((hB x).trans (le_abs_self _)))) (norm_nonneg _) (Real.exp_pos _).le
    · have hx' : R+1 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)
      have hxc : R+(φ n).rOut < ‖x‖ := (add_le_add_right (hφ1 n) R).trans_lt hx'
      rw [C.cutConvDualRaw_zero_radius (GraphCutoff.contDiff_cut _).continuous _ hb hb0 hxc,hb0 x (by linarith),sub_zero,smul_zero,norm_zero]
      exact norm_nonneg _
  · intro x
    simpa only [sub_self,smul_zero] using ((C.cutConvDualRaw_tendsto hφ hb hbc x).sub_const (b x)).const_smul (wt s x)

end Chart

end Bost.Lafforgue

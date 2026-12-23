module

public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Bost.LocallyCompact.RegularRepresentation

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
    {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] (μ : Measure G)

local notation "V" => E.hilbert.V

omit [StarModule 𝕜 B] in
omit [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem integrable_weighted_orbit (T : V →L[𝕜] V) {w : G → ℝ} (hw : Integrable w μ) (x : V) :
    Integrable (fun g => w g • E.translateMap g T x) μ := by
  have hm := hw.aestronglyMeasurable.smul (E.continuous_translate_apply T x).aestronglyMeasurable
  refine (hw.norm.mul_const (‖T‖ * ‖x‖)).mono' hm (ae_of_all _ fun g => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (((E.translateMap g T).le_opNorm x).trans_eq (by
    rw [E.norm_translateMap_apply g T])) (norm_nonneg _)

omit [StarModule 𝕜 B] in
omit [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem norm_weighted_orbit_integral_le (T : V →L[𝕜] V) (w : G → ℝ)
    (hw : Integrable w μ) (x : V) :
    ‖∫ g, w g • E.translateMap g T x ∂μ‖ ≤ (∫ g, ‖w g‖ ∂μ) * ‖T‖ * ‖x‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_assoc, ← integral_mul_const]
  apply integral_mono (E.integrable_weighted_orbit μ T hw x).norm (hw.norm.mul_const _)
  intro g
  change ‖w g • E.translateMap g T x‖ ≤ ‖w g‖ * (‖T‖ * ‖x‖)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (((E.translateMap g T).le_opNorm x).trans_eq (by
    rw [E.norm_translateMap_apply g T])) (norm_nonneg _)

def averageOperator (T : V →L[𝕜] V) (w : G → ℝ) (hw : Integrable w μ) : V →L[𝕜] V :=
  ({ toFun := fun x => ∫ g, w g • E.translateMap g T x ∂μ
     map_add' x y := by
       simp only [map_add, smul_add]
       exact integral_add (E.integrable_weighted_orbit μ T hw x) (E.integrable_weighted_orbit μ T hw y)
     map_smul' r x := by
       simp only [map_smul, RingHom.id_apply, smul_comm (w _) r]
       exact integral_smul r _ } : V →ₗ[𝕜] V).mkContinuous
    ((∫ g, ‖w g‖ ∂μ) * ‖T‖) (E.norm_weighted_orbit_integral_le μ T w hw)

omit [StarModule 𝕜 B] in
theorem averageOperator_apply (T : V →L[𝕜] V) (w : G → ℝ) (hw : Integrable w μ) (x : V) :
    E.averageOperator μ T w hw x = ∫ g, w g • E.translateMap g T x ∂μ := rfl

omit [StarModule 𝕜 B] in
theorem norm_averageOperator_le (T : V →L[𝕜] V) (w : G → ℝ) (hw : Integrable w μ) :
    ‖E.averageOperator μ T w hw‖ ≤ (∫ g, ‖w g‖ ∂μ) * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
    (E.norm_weighted_orbit_integral_le μ T w hw)

omit [StarModule 𝕜 B] in
theorem averageOperator_weight_congr (T : V →L[𝕜] V) {w u : G → ℝ}
    (hw : Integrable w μ) (hu : Integrable u μ) (h : w =ᵐ[μ] u) :
    E.averageOperator μ T w hw = E.averageOperator μ T u hu := by
  apply ContinuousLinearMap.ext
  intro x
  exact integral_congr_ae (h.mono fun g hg => congrArg (fun r : ℝ => r • E.translateMap g T x) hg)

omit [StarModule 𝕜 B] in
theorem averageOperator_weight_sub (T : V →L[𝕜] V) {w u : G → ℝ}
    (hw : Integrable w μ) (hu : Integrable u μ) :
    E.averageOperator μ T (w-u) (hw.sub hu) = E.averageOperator μ T w hw - E.averageOperator μ T u hu := by
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g, (w g-u g) • E.translateMap g T x ∂μ) =
    (∫ g, w g • E.translateMap g T x ∂μ) - ∫ g, u g • E.translateMap g T x ∂μ
  simpa only [sub_smul] using integral_sub (E.integrable_weighted_orbit μ T hw x) (E.integrable_weighted_orbit μ T hu x)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [StarModule 𝕜 B] [E.StronglyContinuous] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
private theorem translateMap_assoc (g h : G) (T : V →L[𝕜] V) :
    E.translateMap (g*h) T = E.translateMap g (E.translateMap h T) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [E.translateMap_apply, mul_inv_rev, E.act_mul]

variable [IsMulLeftInvariant μ]

omit [StarModule 𝕜 B] in
theorem translate_averageOperator (T : V →L[𝕜] V) (w : G → ℝ) (hw : Integrable w μ) (h : G) :
    E.translateMap h (E.averageOperator μ T w hw) =
      E.averageOperator μ T (fun g => w (h⁻¹*g)) ((measurePreserving_mul_left μ h⁻¹).integrable_comp_of_integrable hw) := by
  apply ContinuousLinearMap.ext
  intro x
  let U := (E.act h).toLinearIsometry.toContinuousLinearMap
  rw [E.translateMap_apply, E.averageOperator_apply, E.averageOperator_apply]
  change U (∫ g, w g • E.translateMap g T (E.act h⁻¹ x) ∂μ) = _
  rw [← U.integral_comp_comm (E.integrable_weighted_orbit μ T hw (E.act h⁻¹ x))]
  rw [← integral_mul_left_eq_self (fun g => w (h⁻¹*g) • E.translateMap g T x) h]
  apply integral_congr_ae
  exact ae_of_all _ (fun g => by
    change U (w g • E.translateMap g T (E.act h⁻¹ x)) =
      w (h⁻¹*(h*g)) • E.translateMap (h*g) T x
    rw [← mul_assoc, inv_mul_cancel, one_mul, E.translateMap_assoc]
    exact (U.restrictScalars ℝ).map_smul (w g) (E.translateMap g T (E.act h⁻¹ x)))

def averageOperatorL1 (T : V →L[𝕜] V) (w : Lp ℝ 1 μ) : V →L[𝕜] V :=
  E.averageOperator μ T w (L1.integrable_coeFn w)

omit [μ.IsMulLeftInvariant] [StarModule 𝕜 B] in
theorem averageOperatorL1_lipschitz (T : V →L[𝕜] V) : LipschitzWith ‖T‖₊ (E.averageOperatorL1 μ T) := by
  apply LipschitzWith.of_dist_le_mul
  intro w u
  rw [dist_eq_norm, dist_eq_norm, coe_nnnorm]
  change ‖E.averageOperator μ T w _ - E.averageOperator μ T u _‖ ≤ ‖T‖ * ‖w-u‖
  rw [← E.averageOperator_weight_sub]
  refine (E.norm_averageOperator_le μ T _ _).trans_eq ?_
  have h : (∫ g, ‖w g-u g‖ ∂μ) = ‖w-u‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((Lp.coeFn_sub w u).symm.mono fun g hg => congrArg norm hg)
  change (∫ g, ‖w g-u g‖ ∂μ) * ‖T‖ = ‖T‖ * ‖w-u‖
  rw [h, mul_comm]

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [StarModule 𝕜 B] in
theorem continuous_translate_averageOperatorL1 (T : V →L[𝕜] V) (w : Lp ℝ 1 μ) :
    Continuous fun g : G => E.translateMap g (E.averageOperatorL1 μ T w) := by
  let S (g : G) := Lp.compMeasurePreserving (fun h => g⁻¹*h) (measurePreserving_mul_left μ g⁻¹) w
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  have hS : Continuous S := continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (1 : ENNReal) ≠ ⊤)
  refine ((E.averageOperatorL1_lipschitz μ T).continuous.comp hS).congr fun g => ?_
  change E.averageOperator μ T (S g) (L1.integrable_coeFn (S g)) =
    E.translateMap g (E.averageOperator μ T w (L1.integrable_coeFn w))
  rw [E.translate_averageOperator]
  exact E.averageOperator_weight_congr μ T (L1.integrable_coeFn (S g)) _
    (Lp.coeFn_compMeasurePreserving w (measurePreserving_mul_left μ g⁻¹))

section Adjoints

variable [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [CompleteSpace B]

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageOperatorL1_isAdjoint (T : E.hilbert.adjointable) (w : Lp ℝ 1 μ) :
    E.hilbert.IsAdjoint (E.averageOperatorL1 μ T.val w) (E.averageOperatorL1 μ (star T).val w) := by
  intro x y
  let L := E.hilbert.pairingCLM.flip y
  let R := E.hilbert.innerCLM x
  let S := (star T).val
  change L (∫ g, w g • E.translateMap g T.val x ∂μ) = R (∫ g, w g • E.translateMap g S y ∂μ)
  rw [← L.integral_comp_commSL (fun r z => by simp only [starRingEnd_apply, star_smul, star_trivial])
    (E.integrable_weighted_orbit μ T.val (L1.integrable_coeFn w) x)]
  rw [← R.integral_comp_comm (E.integrable_weighted_orbit μ S (L1.integrable_coeFn w) y)]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  let xg := E.translateMap g T.val x
  let yg := E.translateMap g S y
  calc
    L (w g • xg) = w g • L xg := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smulₛₗ, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal]
      exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) (w g) (L xg)).symm
    _ = w g • R yg := congrArg ((w g) • ·) (E.translate_isAdjoint g (E.hilbert.isAdjoint_star T) x y)
    _ = R (w g • yg) := ((R.restrictScalars ℝ).map_smul _ _).symm

def averageAdjointableL1 (T : E.hilbert.adjointable) (w : Lp ℝ 1 μ) : E.hilbert.adjointable :=
  ⟨E.averageOperatorL1 μ T.val w, E.averageOperatorL1 μ (star T).val w, E.averageOperatorL1_isAdjoint μ T w⟩

theorem continuous_translate_averageAdjointableL1 (T : E.hilbert.adjointable) (w : Lp ℝ 1 μ) :
    Continuous fun g : G => E.translate g (E.averageAdjointableL1 μ T w) :=
  (E.continuous_translate_averageOperatorL1 μ T.val w).subtype_mk _

end Adjoints

end Bost.Analytic.EquivariantHilbertModule

namespace Bost.LocallyCompact

open Set

theorem exists_haarAveragingWeight {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : ∃ w : Lp ℝ 1 μ, (∫ g, w g ∂μ) = 1 := by
  obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds (1 : G)
  have hm := hc.isClosed.measurableSet
  have hfinite := hc.measure_ne_top (μ := μ)
  have hpos := measure_pos_of_mem_nhds (μ := μ) hK
  have hn : μ.real K ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfinite).ne'
  let u := K.indicator (fun _ : G => (μ.real K)⁻¹)
  have hu : Integrable u μ := (integrable_indicator_iff hm).mpr (integrableOn_const hfinite)
  let h := memLp_one_iff_integrable.mpr hu
  refine ⟨h.toLp u, (integral_congr_ae (MemLp.coeFn_toLp h)).trans ?_⟩
  change (∫ g, K.indicator (fun _ : G => (μ.real K)⁻¹) g ∂μ) = 1
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_inv_cancel₀ hn]

end Bost.LocallyCompact

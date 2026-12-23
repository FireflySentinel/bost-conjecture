module

public import Bost.LocallyCompact.KasparovAveraging
public import Bost.Analytic.KasparovLocalizedPerturbation

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure


namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)
    [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ]

local notation "V" => c.E.hilbert.V
local notation "K" => c.E.hilbert.compactOperators

omit [CStarRing A] [μ.IsMulLeftInvariant] in
theorem averageOperatorL1_sub_mul_mem_compact (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) (a : A) :
    (c.E.averageOperatorL1 μ c.operator.val w - c.operator.val) * c.representation a ∈ K := by
  let : NormedSpace 𝕜 ↥(K) :=
    { toModule := (K).module
      norm_smul_le := fun r x => by
        change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
        exact norm_smul_le r (x.val : V →L[𝕜] V) }
  let : NormedSpace ℝ ↥(K) := NormedSpace.restrictScalars ℝ 𝕜 _
  let : SecondCountableTopologyEither G ↥K := secondCountableTopologyEither_of_left G ↥K
  let F := c.operator.val
  let P := c.representation a
  let J (g : G) : K := ⟨(c.E.translateMap g F - F) * P, c.compact_equivariance g a⟩
  have hJ : Continuous J := (c.continuous_equivariance_defect a).subtype_mk _
  have hb (g : G) : ‖J g‖ ≤ 2 * ‖F‖ * ‖P‖ := by
    change ‖(c.E.translateMap g F - F) * P‖ ≤ _
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    rw [c.E.norm_translateMap_apply g F, two_mul]
  let W (g : G) := (RCLike.ofReal (w g) : 𝕜) • J g
  have hW : Integrable W μ := by
    have hm : AEStronglyMeasurable (fun g => (RCLike.ofReal (w g) : 𝕜)) μ :=
      RCLike.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    refine ((L1.integrable_coeFn w).norm.mul_const (2 * ‖F‖ * ‖P‖)).mono'
      (hm.smul hJ.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
    change ‖(RCLike.ofReal (w g) : 𝕜) • (J g).val‖ ≤ ‖w g‖ * (2 * ‖F‖ * ‖P‖)
    rw [norm_smul, RCLike.norm_ofReal, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _)
  let : CompleteSpace K := c.E.hilbert.isClosed_compactOperators.completeSpace_coe
  let Q := ∫ g, W g ∂μ
  suffices he : (c.E.averageOperatorL1 μ F w - F) * P = Q.val by
    rw [he]
    exact Q.property
  apply ContinuousLinearMap.ext
  intro x
  let L : K →L[𝕜] V := (ContinuousLinearMap.apply 𝕜 V x).comp (K).subtypeL
  change c.E.averageOperatorL1 μ F w (P x) - F (P x) = L Q
  have hL : (∫ g, L (W g) ∂μ) = L Q :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := 𝕜) (μ := μ) (φ := W) L hW
  rw [← hL]
  have hconst : (∫ g, w g • F (P x) ∂μ) = F (P x) := by rw [integral_smul_const, hw, one_smul]
  rw [← hconst, EquivariantHilbertModule.averageOperatorL1, EquivariantHilbertModule.averageOperator_apply,
    ← integral_sub (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) (P x))
      ((L1.integrable_coeFn w).smul_const (F (P x)))]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change w g • c.E.translateMap g F (P x) - w g • F (P x) =
      (RCLike.ofReal (w g) : 𝕜) • (c.E.translateMap g F (P x) - F (P x))
    rw [← smul_sub]
    exact RCLike.real_smul_eq_coe_smul _ _

end Bost.Analytic.ContinuousKasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle

open scoped Topology
open EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)
    [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ]

local notation "V" => c.E.hilbert.V
local notation "K" => c.E.hilbert.compactOperators

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem left_localized_eq (a : A) (g : G) :
    c.representation a * (c.E.translateMap g c.operator.val-c.operator.val) =
      (c.E.translateMap g c.operator.val-c.operator.val) * c.representation a -
        (c.E.translateMap g (c.operator.val*c.representation (α g⁻¹ a) - c.representation (α g⁻¹ a)*c.operator.val) -
          (c.operator.val*c.representation a - c.representation a*c.operator.val)) := by
  rw [map_sub, c.E.translateMap_mul, c.E.translateMap_mul, c.representation_equivariant,
    ← α.mul_apply, mul_inv_cancel, α.one_apply]
  noncomm_ring

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem continuous_left_localized (a : A) :
    Continuous fun g : G => c.representation a * (c.E.translateMap g c.operator.val-c.operator.val) := by
  let : α.StronglyContinuous := c.continuous_domain
  let F (b : A) := c.operator.val*c.representation b - c.representation b*c.operator.val
  let P : A →L[ℂ] (V →L[ℂ] V) :=
    ({ toFun := c.representation
       map_add' := map_add c.representation
       map_smul' := map_smul c.representation } : A →ₗ[ℂ] (V →L[ℂ] V)).mkContinuous 1
         (fun b => (c.representation_bound b).trans_eq (one_mul _).symm)
  have hF : Continuous F := (continuous_const.mul P.continuous).sub (P.continuous.mul continuous_const)
  let J (g : G) : K := ⟨F (α g⁻¹ a), c.compact_commutator _⟩
  have hJ : Continuous J := ((hF.comp ((IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp
    continuous_inv))).subtype_mk _
  have hc := c.E.continuous_translate_compact_uncurry.comp (continuous_id.prodMk hJ)
  exact ((c.continuous_equivariance_defect a).sub (hc.sub continuous_const)).congr
    fun g => (c.left_localized_eq a g).symm

omit [μ.IsMulLeftInvariant] in
theorem mul_averageOperatorL1_sub_mem_compact (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) (a : A) :
    c.representation a * (c.E.averageOperatorL1 μ c.operator.val w - c.operator.val) ∈ K := by
  let : NormedSpace ℂ ↥(K) :=
    { toModule := (K).module
      norm_smul_le := fun r x => by
        change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
        exact norm_smul_le r (x.val : V →L[ℂ] V) }
  let : NormedSpace ℝ ↥(K) := NormedSpace.restrictScalars ℝ ℂ _
  let : SecondCountableTopologyEither G ↥K := secondCountableTopologyEither_of_left G ↥K
  let F := c.operator.val
  let P := c.representation a
  let J (g : G) : K := ⟨P * (c.E.translateMap g F-F), by
    rw [c.left_localized_eq]
    exact (K).sub_mem (c.compact_equivariance g a) ((K).sub_mem
      (c.E.translate_mem_compact g (c.compact_commutator (α g⁻¹ a))) (c.compact_commutator a))⟩
  have hJ : Continuous J := (c.continuous_left_localized a).subtype_mk _
  have hb (g : G) : ‖J g‖ ≤ ‖P‖ * (2*‖F‖) := by
    change ‖P*(c.E.translateMap g F-F)‖ ≤ _
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    rw [c.E.norm_translateMap_apply g F, two_mul]
  let W (g : G) := (RCLike.ofReal (w g) : ℂ) • J g
  have hW : Integrable W μ := by
    have hm : AEStronglyMeasurable (fun g => (RCLike.ofReal (w g) : ℂ)) μ :=
      RCLike.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    refine ((L1.integrable_coeFn w).norm.mul_const (‖P‖*(2*‖F‖))).mono'
      (hm.smul hJ.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
    change ‖(RCLike.ofReal (w g) : ℂ) • (J g).val‖ ≤ ‖w g‖ * (‖P‖ * (2 * ‖F‖))
    rw [norm_smul, RCLike.norm_ofReal, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _)
  let : CompleteSpace K := c.E.hilbert.isClosed_compactOperators.completeSpace_coe
  let Q := ∫ g, W g ∂μ
  suffices he : P*(c.E.averageOperatorL1 μ F w - F) = Q.val by
    rw [he]
    exact Q.property
  apply ContinuousLinearMap.ext
  intro x
  let L : K →L[ℂ] V := (ContinuousLinearMap.apply ℂ V x).comp (K).subtypeL
  let R := P.restrictScalars ℝ
  change R ((∫ g, w g • c.E.translateMap g F x ∂μ) - F x) = L Q
  have hL : (∫ g, L (W g) ∂μ) = L Q :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (μ := μ) (φ := W) L hW
  rw [← hL]
  have hconst : (∫ g, w g • F x ∂μ) = F x := by rw [integral_smul_const, hw, one_smul]
  rw [← hconst, ← integral_sub (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) x)
    ((L1.integrable_coeFn w).smul_const (F x))]
  have hInt : Integrable (fun g => w g • c.E.translateMap g F x - w g • F x) μ :=
    (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) x).sub
    ((L1.integrable_coeFn w).smul_const (F x))
  rw [← R.integral_comp_comm hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change R (w g • c.E.translateMap g F x - w g • F x) =
      (RCLike.ofReal (w g) : ℂ) • R (c.E.translateMap g F x-F x)
    rw [← smul_sub, R.map_smul]
    exact RCLike.real_smul_eq_coe_smul _ _

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageAdjointableL1_odd (w : Lp ℝ 1 μ) :
    c.grading * c.E.averageAdjointableL1 μ c.operator w = -(c.E.averageAdjointableL1 μ c.operator w * c.grading) := by
  let F := c.operator.val
  let T := c.grading.val
  have h (g : G) : T*(c.E.translateMap g F) = -(c.E.translateMap g F*T) := by
    have hg : c.E.translateMap g T = T := congrArg Subtype.val (c.grading_equivariant g)
    have ho : T*F = -(F*T) := congrArg Subtype.val c.operator_odd
    have q := congrArg (c.E.translateMap g) ho
    rw [map_neg, c.E.translateMap_mul, c.E.translateMap_mul, hg] at q
    exact q
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  let S := T.restrictScalars ℝ
  change S (∫ g, w g • c.E.translateMap g F x ∂μ) =
    -(∫ g, w g • c.E.translateMap g F (T x) ∂μ)
  rw [← S.integral_comp_comm (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) x), ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change S (w g • c.E.translateMap g F x) = -(w g • c.E.translateMap g F (T x))
    rw [S.map_smul, ← smul_neg]
    exact congrArg ((w g) • ·) (DFunLike.congr_fun (h g) x)

theorem operatorOdd_sub {R : Type*} [Ring R] (e H F : R)
    (hH : e * H = -(H * e)) (hF : e * F = -(F * e)) :
    e * (H - F) = -((H - F) * e) := by
  rw [mul_sub, sub_mul, hH, hF, neg_sub_neg, neg_sub]

theorem continuous_localized_sub_mul {T R : Type*} [TopologicalSpace T] [NormedRing R]
    {f : T → R} (hf : Continuous f) (F P : R) : Continuous fun t => (f t - F) * P :=
  (hf.sub (continuous_const (y := F))).mul_const P

def haarSmoothedCycle (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) : ContinuousKasparovCycle α β := by
  let : Ring ↥c.E.hilbert.adjointable := c.E.hilbert.adjointableRing
  let H : c.E.hilbert.adjointable := c.E.averageAdjointableL1 μ c.operator w
  let F : c.E.hilbert.adjointable := c.operator
  let D : c.E.hilbert.adjointable := H - F
  have hD : c.grading * D = -(D * c.grading) :=
    operatorOdd_sub c.grading H F (c.averageAdjointableL1_odd μ w) c.operator_odd
  have ha := c.toKasparovCycle.admissibleOperator_add_locallyCompact D hD
    (c.mul_averageOperatorL1_sub_mem_compact μ w hw) (c.averageOperatorL1_sub_mul_mem_compact μ w hw)
  have he : F+D = H := by
    change F+(H-F) = H
    rw [add_comm F, sub_add_cancel]
  rw [he] at ha
  let c' := c.toKasparovCycle.ofOperator ⟨H,ha⟩
  refine ⟨c', c.continuous_domain, c.continuous_codomain, c.continuous_module, ?_⟩
  intro a
  change Continuous fun g : G => (c.E.translateMap g H.val-H.val)*c.representation a
  let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
  have hcont : Continuous (fun g : G => c.E.translateMap g H.val) :=
    continuous_subtype_val.comp (c.E.continuous_translate_averageAdjointableL1 μ c.operator w)
  exact continuous_localized_sub_mul (R := V →L[ℂ] V) hcont H.val (c.representation a)

theorem continuous_haarSmoothedCycle_orbit (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    Continuous fun g : G => c.E.translate g (c.haarSmoothedCycle μ w hw).operator :=
  c.E.continuous_translate_averageAdjointableL1 μ c.operator w

end Bost.Analytic.ContinuousKasparovCycle

module

public import Bost.KK.Existence.Separable
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.LocallyCompact.KasparovAveraging
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open TopologicalSpace Set

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

theorem compactMaps_separable [SeparableSpace M.V] : SeparableSpace M.compactOperators := by
  let f (p : M.V × M.V) := M.rankOne p.1 p.2
  have hf : Continuous f := continuous_subtype_val.comp M.continuous_generalAdjointableRankOne_pair
  have h₁ : IsSeparable (Set.range f) := isSeparable_range hf
  have h₂ : IsSeparable (M.compactOperators : Set (M.V →L[𝕜] M.V)) := by
    change IsSeparable (closure ((Submodule.span 𝕜 (Set.range f) : Submodule 𝕜 (M.V →L[𝕜] M.V)) : Set (M.V →L[𝕜] M.V)))
    exact (h₁.span (R := 𝕜)).closure
  exact h₂.separableSpace

theorem measurable_compactOrbit {X : Type*} [MeasurableSpace X] [SeparableSpace M.V]
    [MeasurableSpace M.compactOperators] [BorelSpace M.compactOperators]
    [MeasurableSpace M.V] [BorelSpace M.V]
    (u : X → M.compactOperators) (hu : ∀ v : M.V, Measurable (fun x => (u x).val v)) : Measurable u := by
  let : SeparableSpace M.compactOperators := M.compactMaps_separable
  let : CompleteSpace M.compactOperators := M.isClosed_compactOperators.completeSpace_coe
  let v := denseSeq M.V
  let eval (Q : M.compactOperators) (n : ℕ) := Q.val (v n)
  have hC : Continuous eval :=
    continuous_pi fun n => (ContinuousLinearMap.apply 𝕜 M.V (v n)).continuous.comp continuous_subtype_val
  have hI : Function.Injective eval := by
    intro j k hjk
    apply Subtype.ext
    ext x
    refine isClosed_property (denseRange_denseSeq M.V)
      (isClosed_eq j.val.continuous k.val.continuous) ?_ x
    exact fun n => congrFun hjk n
  exact (hC.measurableEmbedding hI).measurable_comp_iff.mp (Measurable.of_eval fun n => hu (v n))

end Bost.Analytic.HilbertModule

namespace Bost.Analytic.KasparovCycle

open Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure Bost.KK.Uniqueness


variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)
    [c.E.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ]

local notation "V" => c.E.hilbert.V
local notation "K" => c.E.hilbert.compactOperators

omit [CStarRing A] [μ.IsMulLeftInvariant] in
theorem generalAverage_right_compact [TopologicalSpace.SeparableSpace V] (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) (a : A) :
    (c.E.averageOperatorL1 μ c.operator.val w - c.operator.val) * c.representation a ∈ K := by
  let : NormedSpace 𝕜 ↥(K) :=
    { toModule := (K).module
      norm_smul_le := fun r x => by
        change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
        exact norm_smul_le r (x.val : V →L[𝕜] V) }
  let : NormedSpace ℝ ↥(K) := NormedSpace.restrictScalars ℝ 𝕜 _
  let F := c.operator.val
  let P := c.representation a
  let J (g : G) : K := ⟨(c.E.translateMap g F - F) * P, c.compact_equivariance g a⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace K := c.E.hilbert.compactMaps_separable
  let : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  have hJ : Measurable J := c.E.hilbert.measurable_compactOrbit J fun x =>
    (((c.E.continuous_translate_apply F (P x))).sub continuous_const).measurable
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


variable [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [CompleteSpace B]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
omit [CStarRing A] in
theorem generalAverage_odd (w : Lp ℝ 1 μ) :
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


omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
omit [CStarRing A] in
theorem generalAverage_selfadjoint (hc : star c.operator = c.operator) (w : Lp ℝ 1 μ) :
    star (c.E.averageAdjointableL1 μ c.operator w) = c.E.averageAdjointableL1 μ c.operator w := by
  let H := c.E.averageAdjointableL1 μ c.operator w
  apply Subtype.ext
  have h := c.E.averageOperatorL1_isAdjoint μ c.operator w
  rw [hc] at h
  exact (c.E.hilbert.isAdjoint_star H).unique
    (show c.E.hilbert.IsAdjoint H.val H.val from h)

omit [CStarRing A] in
omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem generalAverage_left_compact [TopologicalSpace.SeparableSpace V]
    (hc : star c.operator = c.operator) (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) (a : A) :
    c.representation a * ((c.E.averageAdjointableL1 μ c.operator w).val-c.operator.val) ∈ K := by
  let D := c.E.averageAdjointableL1 μ c.operator w-c.operator
  have hStar : star D=D := by
    dsimp only [D]
    rw [star_sub,c.generalAverage_selfadjoint μ hc w,hc]
  have h := rep_mul_star_mem_compact c D (c.generalAverage_right_compact μ w hw) a
  rw [hStar] at h
  exact h

theorem odd_difference {R : Type*} [Ring R] (t x y : R)
    (hx : t*x = -(x*t)) (hy : t*y = -(y*t)) : t*(x-y) = -((x-y)*t) := by
  rw [mul_sub, sub_mul, hx, hy, neg_sub_neg, neg_sub]

def generalSmoothedCycle [TopologicalSpace.SeparableSpace V]
    (hc : star c.operator = c.operator) (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) : KasparovCycle α β := by
  let H := c.E.averageAdjointableL1 μ c.operator w
  let D := H-c.operator
  have ho : c.grading*D=-(D*c.grading) :=
    odd_difference c.grading H c.operator (c.generalAverage_odd μ w) c.operator_odd
  have ha := admissible_add_local c D ho (c.generalAverage_left_compact μ hc w hw)
    (c.generalAverage_right_compact μ w hw)
  have h : c.operator+D=H := by
    change c.operator+(H-c.operator)=H
    rw [add_comm c.operator,sub_add_cancel]
  exact c.ofOperator ⟨H,h ▸ ha⟩

end Bost.Analytic.KasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle


open MeasureTheory MeasureTheory.Measure

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)
    [c.E.StronglyContinuous] [TopologicalSpace.SeparableSpace c.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [CompleteSpace B]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

theorem continuous_difference_mul {X R : Type*} [TopologicalSpace X] [NormedRing R]
    {f : X → R} (hf : Continuous f) (a b : R) : Continuous fun x => (f x - a) * b :=
  (hf.sub continuous_const).mul continuous_const

def generalSmoothedContinuousCycle (hc : star c.operator=c.operator)
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) : ContinuousKasparovCycle α β :=
  ⟨c.toKasparovCycle.generalSmoothedCycle μ hc w hw, c.continuous_domain, c.continuous_codomain,
    (by change c.E.StronglyContinuous; exact c.continuous_module), fun a => by
      let H := c.E.averageAdjointableL1 μ c.operator w
      change Continuous fun g : G => (c.E.translateMap g H.val-H.val)*c.representation a
      have h : Continuous (fun g : G => (c.E.translate g H).val) :=
        continuous_subtype_val.comp (c.E.continuous_translate_averageAdjointableL1 μ c.operator w)
      exact continuous_difference_mul h H.val (c.representation a)⟩

omit [CStarRing A] in
theorem generalSmoothedContinuousCycle_orbit (hc : star c.operator=c.operator)
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    Continuous fun g : G => c.E.translate g (c.generalSmoothedContinuousCycle μ hc w hw).operator :=
  c.E.continuous_translate_averageAdjointableL1 μ c.operator w

end Bost.Analytic.ContinuousKasparovCycle

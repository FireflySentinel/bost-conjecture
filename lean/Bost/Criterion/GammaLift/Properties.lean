module

public import Bost.Criterion.GammaLift.Operator
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.GammaLift

open KK Analytic Statement

universe u v

theorem integral_mem_realSubmodule {X F : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (K : Submodule ℝ F)
    (hK : IsClosed (K : Set F)) (φ : X → F) (hφ : Integrable φ ν) (h : ∀ x, φ x ∈ K) :
    ∫ x, φ x ∂ν ∈ K := by
  have : IsClosed (K : Set F) := hK
  refine (Submodule.Quotient.mk_eq_zero K).mp ?_
  change K.mkQL (∫ x, φ x ∂ν) = 0
  rw [← K.mkQL.integral_comp_comm hφ]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    (Submodule.Quotient.mk_eq_zero K).mpr (h x))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  {A : Obj.{u} ℂ G} (c : (Obj.unit : Obj.{u} ℂ G).Cycle A) (κ : Weight (Y := Y) μ)

local notation "E" => c.E.hilbert.V

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem integrable_weight (y : Y) : Integrable (fun g => κ.function (g⁻¹ • y)) μ := by
  obtain ⟨S, hS, hz⟩ := exists_weight_support μ κ {y} isCompact_singleton
  exact (κ.function.continuous.comp (continuous_inv.smul continuous_const)
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun g hg =>
      hz y (mem_singleton y) g hg)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsHaarMeasure μ]
  [ContinuousSMul G Y] [ProperSMul G Y] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem integral_weight_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (y : Y) (v : V) : ∫ g, (κ.function (g⁻¹ • y) : ℂ) • v ∂μ = v := by
  rw [integral_smul_const, integral_complex_ofReal, κ.integral, Complex.ofReal_one, one_smul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem translateMap_translateMap (g h : G) (T : E →L[ℂ] E) :
    c.E.translateMap g (c.E.translateMap h T) = c.E.translateMap (g * h) T := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [c.E.translateMap_apply, mul_inv_rev, c.E.act_mul]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem integrable_weight_translate (hess : Essential c) (y : Y) (x : E) :
    Integrable (fun g => (κ.function (g⁻¹ • y) : ℂ) • c.E.translateMap g c.operator.val x) μ := by
  have h1 := (integrable_averagedDefect μ c κ hess y).apply_continuousLinearMap x
  have h2 : Integrable (fun g => (κ.function (g⁻¹ • y) : ℂ) • c.operator.val x) μ :=
    (integrable_weight μ κ y).ofReal.smul_const _
  refine (h1.add h2).congr (Eventually.of_forall fun g => ?_)
  change (κ.function (g⁻¹ • y) : ℂ) • (c.E.translateMap g c.operator.val x - c.operator.val x) +
    (κ.function (g⁻¹ • y) : ℂ) • c.operator.val x = _
  rw [smul_sub, sub_add_cancel]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem averaged_apply (hess : Essential c) (y : Y) (x : E) :
    averaged μ c κ y x =
      ∫ g, (κ.function (g⁻¹ • y) : ℂ) • c.E.translateMap g c.operator.val x ∂μ := by
  have h1 := integrable_averagedDefect μ c κ hess y
  have h2 : Integrable (fun g => (κ.function (g⁻¹ • y) : ℂ) • c.operator.val x) μ :=
    (integrable_weight μ κ y).ofReal.smul_const _
  change c.operator.val x + averagedDefect μ c κ y x = _
  rw [averagedDefect, ContinuousLinearMap.integral_apply h1]
  conv_lhs => arg 1; rw [← integral_weight_smul μ κ y (c.operator.val x)]
  have h3 : Integrable (fun g => ((κ.function (g⁻¹ • y) : ℂ) • defect c g) x) μ :=
    h1.apply_continuousLinearMap x
  rw [← integral_add h2 h3]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change (κ.function (g⁻¹ • y) : ℂ) • c.operator.val x +
    (κ.function (g⁻¹ • y) : ℂ) • (c.E.translateMap g c.operator.val x - c.operator.val x) = _
  rw [smul_sub, add_sub_cancel]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem norm_averaged_le (hess : Essential c) (y : Y) :
    ‖averaged μ c κ y‖ ≤ ‖c.operator.val‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [averaged_apply μ c κ hess]
  refine (norm_integral_le_of_norm_le ((integrable_weight μ κ y).mul_const
    (‖c.operator.val‖ * ‖x‖)) (Eventually.of_forall fun g => ?_)).trans_eq ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (κ.nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (κ.nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (c.E.norm_translateMap_apply g _).le
  · rw [integral_mul_const, κ.integral, one_mul]

def selfAdjointOperators : Submodule ℝ (E →L[ℂ] E) where
  carrier := {T | c.E.hilbert.IsAdjoint T T}
  zero_mem' x y := by
    change c.E.hilbert.inner 0 y = c.E.hilbert.inner x 0
    rw [← c.E.hilbert.inner_star y 0, ← zero_smul ℂ (0 : E), c.E.hilbert.inner_smul, zero_smul,
      star_zero, c.E.hilbert.inner_smul, zero_smul]
  add_mem' {S T} hS hT x y := by
    change c.E.hilbert.inner (S x + T x) y = c.E.hilbert.inner x (S y + T y)
    rw [← c.E.hilbert.inner_star y, c.E.hilbert.inner_add, star_add, c.E.hilbert.inner_star,
      c.E.hilbert.inner_star, hS x y, hT x y, c.E.hilbert.inner_add]
  smul_mem' r T hT x y := by
    change c.E.hilbert.inner ((r : ℂ) • T x) y = c.E.hilbert.inner x ((r : ℂ) • T y)
    rw [← c.E.hilbert.inner_star y, c.E.hilbert.inner_smul, star_smul, c.E.hilbert.inner_star,
      hT x y, c.E.hilbert.inner_smul, Complex.star_def, Complex.conj_ofReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem isClosed_selfAdjointOperators :
    IsClosed (selfAdjointOperators c : Set (E →L[ℂ] E)) := by
  have h : (selfAdjointOperators c : Set (E →L[ℂ] E)) =
      ⋂ x : E, ⋂ y : E, {T | c.E.hilbert.inner (T x) y = c.E.hilbert.inner x (T y)} := by
    ext T
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_
  · exact c.E.hilbert.continuous_pairing.comp
      ((ContinuousLinearMap.apply ℂ E x).continuous.prodMk continuous_const)
  · exact c.E.hilbert.continuous_pairing.comp
      (continuous_const.prodMk (ContinuousLinearMap.apply ℂ E y).continuous)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem isAdjoint_translate_operator (hsa : star c.operator = c.operator) (g : G) :
    c.E.hilbert.IsAdjoint (c.E.translateMap g c.operator.val)
      (c.E.translateMap g c.operator.val) := by
  have hF : c.E.hilbert.IsAdjoint c.operator.val c.operator.val := by
    have h := c.E.hilbert.isAdjoint_star c.operator
    rwa [hsa] at h
  have h (u y : E) : c.E.hilbert.inner (c.E.act g u) y =
      A.alg.action g (c.E.hilbert.inner u (c.E.act g⁻¹ y)) := by
    rw [← c.E.act_inner, ← c.E.act_mul, mul_inv_cancel, c.E.act_one]
  have h' (u x : E) : c.E.hilbert.inner x (c.E.act g u) =
      A.alg.action g (c.E.hilbert.inner (c.E.act g⁻¹ x) u) := by
    rw [← c.E.act_inner, ← c.E.act_mul, mul_inv_cancel, c.E.act_one]
  intro x y
  rw [c.E.translateMap_apply, c.E.translateMap_apply, h, h', hF]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem isAdjoint_averaged (hess : Essential c) (hsa : star c.operator = c.operator) (y : Y) :
    c.E.hilbert.IsAdjoint (averaged μ c κ y) (averaged μ c κ y) := by
  have hF : c.operator.val ∈ selfAdjointOperators c := by
    have h := c.E.hilbert.isAdjoint_star c.operator
    rwa [hsa] at h
  have hK : averagedDefect μ c κ y ∈ selfAdjointOperators c := by
    refine integral_mem_realSubmodule μ (selfAdjointOperators c) (isClosed_selfAdjointOperators c)
      _ (integrable_averagedDefect μ c κ hess y) fun g => ?_
    change (((κ.function (g⁻¹ • y) : ℝ)) : ℂ) • defect c g ∈ selfAdjointOperators c
    exact (selfAdjointOperators c).smul_mem (κ.function (g⁻¹ • y))
      ((selfAdjointOperators c).sub_mem (isAdjoint_translate_operator c hsa g) hF)
  exact (selfAdjointOperators c).add_mem hF hK

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem translateMap_averaged (hess : Essential c) (g : G) (y : Y) :
    c.E.translateMap g (averaged μ c κ (g⁻¹ • y)) = averaged μ c κ y := by
  have h1 : c.E.translateMap g (averagedDefect μ c κ (g⁻¹ • y)) =
      ∫ h, (κ.function (h⁻¹ • y) : ℂ) • (c.E.translateMap h c.operator.val -
        c.E.translateMap g c.operator.val) ∂μ := by
    rw [averagedDefect, ← (c.E.translateMap g).integral_comp_comm
      (integrable_averagedDefect μ c κ hess _), ← integral_mul_left_eq_self
      (fun h => (κ.function (h⁻¹ • y) : ℂ) • (c.E.translateMap h c.operator.val -
        c.E.translateMap g c.operator.val)) g]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    change c.E.translateMap g ((κ.function (h⁻¹ • g⁻¹ • y) : ℂ) • defect c h) =
      (κ.function ((g * h)⁻¹ • y) : ℂ) •
        (c.E.translateMap (g * h) c.operator.val - c.E.translateMap g c.operator.val)
    rw [map_smul, defect, map_sub, translateMap_translateMap, mul_inv_rev, mul_smul]
  have h2 : (∫ h, (κ.function (h⁻¹ • y) : ℂ) • (c.E.translateMap h c.operator.val -
      c.E.translateMap g c.operator.val) ∂μ) =
      averagedDefect μ c κ y + (c.operator.val - c.E.translateMap g c.operator.val) := by
    have h3 : Integrable (fun h => (κ.function (h⁻¹ • y) : ℂ) •
        (c.operator.val - c.E.translateMap g c.operator.val)) μ :=
      (integrable_weight μ κ y).ofReal.smul_const _
    conv_rhs => arg 2; rw [← integral_weight_smul μ κ y
      (c.operator.val - c.E.translateMap g c.operator.val)]
    rw [averagedDefect, ← integral_add (integrable_averagedDefect μ c κ hess y) h3]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    change _ = (κ.function (h⁻¹ • y) : ℂ) • (c.E.translateMap h c.operator.val - c.operator.val) +
      (κ.function (h⁻¹ • y) : ℂ) • (c.operator.val - c.E.translateMap g c.operator.val)
    rw [← smul_add, sub_add_sub_cancel]
  rw [averaged, map_add, h1, h2, averaged]
  abel

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem grading_mul_averaged (hess : Essential c) (y : Y) :
    c.grading.val * averaged μ c κ y = -(averaged μ c κ y * c.grading.val) := by
  have hF : c.grading.val * c.operator.val = -(c.operator.val * c.grading.val) :=
    congrArg Subtype.val c.operator_odd
  have hg (g : G) : c.E.translateMap g c.grading.val = c.grading.val :=
    congrArg Subtype.val (c.grading_equivariant g)
  have hd (g : G) : c.grading.val * defect c g = -(defect c g * c.grading.val) := by
    have h : c.grading.val * c.E.translateMap g c.operator.val =
        -(c.E.translateMap g c.operator.val * c.grading.val) := by
      have h1 := congrArg (c.E.translateMap g) hF
      rw [c.E.translateMap_mul, map_neg, c.E.translateMap_mul, hg] at h1
      exact h1
    rw [defect, mul_sub, sub_mul, h, hF]
    abel
  have hint := integrable_averagedDefect μ c κ hess y
  have hK : c.grading.val * averagedDefect μ c κ y =
      -(averagedDefect μ c κ y * c.grading.val) := by
    have h1 := (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) c.grading.val).integral_comp_comm hint
    have h2 := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip c.grading.val).integral_comp_comm hint
    change (∫ g, c.grading.val * ((κ.function (g⁻¹ • y) : ℂ) • defect c g) ∂μ) =
      c.grading.val * averagedDefect μ c κ y at h1
    change (∫ g, ((κ.function (g⁻¹ • y) : ℂ) • defect c g) * c.grading.val ∂μ) =
      averagedDefect μ c κ y * c.grading.val at h2
    rw [← h1, ← h2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change c.grading.val * ((κ.function (g⁻¹ • y) : ℂ) • defect c g) =
      -(((κ.function (g⁻¹ • y) : ℂ) • defect c g) * c.grading.val)
    rw [mul_smul_comm, smul_mul_assoc, hd, smul_neg]
  rw [averaged, mul_add, add_mul, hF, hK, neg_add]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem averaged_square_mem_compact (hess : Essential c) (hsa : star c.operator = c.operator)
    (y : Y) : averaged μ c κ y * averaged μ c κ y - 1 ∈ c.E.hilbert.compactOperators := by
  have h1 : c.operator.val * c.operator.val - 1 ∈ c.E.hilbert.compactOperators := by
    have h := c.compact_square (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier)
    rw [representation_one c hess, mul_one] at h
    exact h
  have hK := averagedDefect_mem_compact μ c κ hess y
  let T : c.E.hilbert.adjointable :=
    ⟨averaged μ c κ y, averaged μ c κ y, isAdjoint_averaged μ c κ hess hsa y⟩
  have he : averaged μ c κ y * averaged μ c κ y - 1 =
      (c.operator.val * c.operator.val - 1) + c.operator.val * averagedDefect μ c κ y +
        averagedDefect μ c κ y * T.val := by
    change _ = _ + _ + averagedDefect μ c κ y * averaged μ c κ y
    rw [averaged]
    noncomm_ring
  rw [he]
  exact add_mem (add_mem h1 (c.E.hilbert.adjointable_mul_mem_compact c.operator hK))
    (c.E.hilbert.mul_adjointable_mem_compact T hK)

end Bost.Criterion.GammaLift

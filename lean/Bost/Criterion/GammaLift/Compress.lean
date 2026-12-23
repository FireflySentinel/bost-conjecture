module

public import Bost.Criterion.GammaLift.Class
public import Bost.Criterion.GammaLift.Threshold
public import Bost.KK.Descent.Factorization.ComparisonPerturbation

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar KK.Factorization

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  {A : Obj.{u} ℂ G} (c : (Obj.unit : Obj.{u} ℂ G).Cycle A) (κ : Weight (Y := Z) μ)
  (hess : Essential c) (hsa : star c.operator = c.operator) (hn : ‖c.operator‖ ≤ 1)

local notation "H₀" => c.E.hilbert.V

def pointOperator (y : Z) : c.E.hilbert.adjointable :=
  ⟨averaged μ c κ y, averaged μ c κ y, isAdjoint_averaged μ c κ hess hsa y⟩

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem isSelfAdjoint_pointOperator (y : Z) : IsSelfAdjoint (pointOperator μ c κ hess hsa y) :=
  Subtype.ext ((c.E.hilbert.isAdjoint_star (pointOperator μ c κ hess hsa y)).unique
    (isAdjoint_averaged μ c κ hess hsa y))

include hn in
omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem norm_pointOperator_le (y : Z) : ‖pointOperator μ c κ hess hsa y‖ ≤ 1 :=
  (norm_averaged_le μ c κ hess y).trans hn

omit [T2Space G] in
theorem continuous_pointOperator : Continuous (pointOperator μ c κ hess hsa) :=
  (continuous_averaged μ c κ hess).subtype_mk _

def sharp (y : Z) : c.E.hilbert.adjointable := cfc threshold (pointOperator μ c κ hess hsa y)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem isSelfAdjoint_sharp (y : Z) : IsSelfAdjoint (sharp μ c κ hess hsa y) :=
  cfc_predicate threshold _

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem norm_sharp_le (y : Z) : ‖sharp μ c κ hess hsa y‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun t _ => abs_threshold_le t

include hn in
omit [T2Space G] in
theorem continuous_sharp : Continuous (sharp μ c κ hess hsa) := by
  refine Continuous.cfc' (s := Icc (-1 : ℝ) 1) isCompact_Icc threshold
    (continuous_pointOperator μ c κ hess hsa) (fun y t ht => ?_)
    continuous_threshold.continuousOn (fun y => isSelfAdjoint_pointOperator μ c κ hess hsa y)
  exact abs_le.mp (spectrum_subset_of_norm_le (norm_pointOperator_le μ c κ hess hsa hn y) ht)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem sharp_sub_mem_compact (y : Z) :
    (sharp μ c κ hess hsa y).val - averaged μ c κ y ∈ c.E.hilbert.compactOperators := by
  have h := congrArg Subtype.val
    (cfc_threshold_sub (isSelfAdjoint_pointOperator μ c κ hess hsa y))
  change (sharp μ c κ hess hsa y).val - averaged μ c κ y =
    (1 - averaged μ c κ y * averaged μ c κ y) *
      (cfc thresholdQuotient (pointOperator μ c κ hess hsa y)).val at h
  rw [h]
  refine c.E.hilbert.mul_adjointable_mem_compact _ ?_
  rw [← neg_sub]
  exact neg_mem (averaged_square_mem_compact μ c κ hess hsa y)

def gradingConj : c.E.hilbert.adjointable →⋆ₐ[ℂ] c.E.hilbert.adjointable where
  toFun a := c.grading * a * c.grading
  map_one' := by rw [mul_one, c.grading_square]
  map_mul' a b := by
    have h : c.grading * c.grading = 1 := c.grading_square
    calc c.grading * (a * b) * c.grading
        = c.grading * a * (c.grading * c.grading) * b * c.grading := by
          rw [h, mul_one]
          simp only [mul_assoc]
      _ = c.grading * a * c.grading * (c.grading * b * c.grading) := by
          simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]
  commutes' r := by
    change c.grading * algebraMap ℂ _ r * c.grading = algebraMap ℂ _ r
    rw [← Algebra.commutes, mul_assoc, c.grading_square, mul_one]
  map_star' a := by
    change c.grading * star a * c.grading = star (c.grading * a * c.grading)
    rw [star_mul, star_mul, c.grading_star, mul_assoc]

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_gradingConj : Continuous (gradingConj c) :=
  (continuous_const.mul continuous_id).mul continuous_const

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem grading_mul_sharp (y : Z) :
    c.grading * sharp μ c κ hess hsa y = -(sharp μ c κ hess hsa y * c.grading) := by
  have hF : gradingConj c (pointOperator μ c κ hess hsa y) =
      -pointOperator μ c κ hess hsa y := by
    refine Subtype.ext ?_
    change c.grading.val * averaged μ c κ y * c.grading.val = -averaged μ c κ y
    have h : c.grading.val * c.grading.val = 1 := congrArg Subtype.val c.grading_square
    rw [grading_mul_averaged μ c κ hess y, neg_mul, mul_assoc, h, mul_one]
  have h1 : gradingConj c (sharp μ c κ hess hsa y) = -sharp μ c κ hess hsa y := by
    have h2 := StarAlgHom.map_cfc (gradingConj c) threshold (pointOperator μ c κ hess hsa y)
      continuous_threshold.continuousOn (continuous_gradingConj c)
      (isSelfAdjoint_pointOperator μ c κ hess hsa y)
      ((isSelfAdjoint_pointOperator μ c κ hess hsa y).map (gradingConj c))
    change gradingConj c (sharp μ c κ hess hsa y) =
      cfc threshold (gradingConj c (pointOperator μ c κ hess hsa y)) at h2
    rw [h2, hF, ← cfc_comp_neg threshold _ continuous_threshold.continuousOn
      (isSelfAdjoint_pointOperator μ c κ hess hsa y)]
    simp only [threshold_neg]
    rw [cfc_neg]
    rfl
  have h3 : c.grading * sharp μ c κ hess hsa y * c.grading = -sharp μ c κ hess hsa y := h1
  have h4 := congrArg (· * c.grading) h3
  simp only [mul_assoc, c.grading_square, mul_one, neg_mul] at h4
  exact h4

def translateHom (g : G) : c.E.hilbert.adjointable →⋆ₐ[ℂ] c.E.hilbert.adjointable where
  toFun := c.E.translate g
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change c.E.act g (c.E.act g⁻¹ x) = x
    rw [← c.E.act_mul, mul_inv_cancel, c.E.act_one])
  map_mul' a b := Subtype.ext (c.E.translateMap_mul g a.val b.val)
  map_zero' := Subtype.ext (map_zero (c.E.translateMap g))
  map_add' a b := Subtype.ext (map_add (c.E.translateMap g) a.val b.val)
  commutes' r := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change c.E.act g (r • c.E.act g⁻¹ x) = r • x
    rw [map_smul, ← c.E.act_mul, mul_inv_cancel, c.E.act_one])
  map_star' a := by
    refine Subtype.ext ?_
    have h1 : c.E.hilbert.IsAdjoint (c.E.translate g a).val (c.E.translate g (star a)).val := by
      have h (u y : H₀) : c.E.hilbert.inner (c.E.act g u) y =
          A.alg.action g (c.E.hilbert.inner u (c.E.act g⁻¹ y)) := by
        rw [← c.E.act_inner, ← c.E.act_mul, mul_inv_cancel, c.E.act_one]
      have h' (u x : H₀) : c.E.hilbert.inner x (c.E.act g u) =
          A.alg.action g (c.E.hilbert.inner (c.E.act g⁻¹ x) u) := by
        rw [← c.E.act_inner, ← c.E.act_mul, mul_inv_cancel, c.E.act_one]
      intro x y
      change c.E.hilbert.inner (c.E.translateMap g a.val x) y =
        c.E.hilbert.inner x (c.E.translateMap g (star a).val y)
      rw [c.E.translateMap_apply, c.E.translateMap_apply, h, h', c.E.hilbert.isAdjoint_star a]
    exact (h1.unique (c.E.hilbert.isAdjoint_star (c.E.translate g a))).symm ▸ rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_translateHom (g : G) : Continuous (translateHom c g) :=
  ((c.E.translateMap g).continuous.comp continuous_subtype_val).subtype_mk _

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space G] in
theorem translate_sharp (g : G) (y : Z) :
    c.E.translate g (sharp μ c κ hess hsa (g⁻¹ • y)) = sharp μ c κ hess hsa y := by
  have h := StarAlgHom.map_cfc (translateHom c g) threshold
    (pointOperator μ c κ hess hsa (g⁻¹ • y)) continuous_threshold.continuousOn
    (continuous_translateHom c g) (isSelfAdjoint_pointOperator μ c κ hess hsa _)
    ((isSelfAdjoint_pointOperator μ c κ hess hsa _).map (translateHom c g))
  have hF : translateHom c g (pointOperator μ c κ hess hsa (g⁻¹ • y)) =
      pointOperator μ c κ hess hsa y :=
    Subtype.ext (translateMap_averaged μ c κ hess g y)
  rw [hF] at h
  exact h

def sharpFamily : BoundedContinuousFunction Z (H₀ →L[ℂ] H₀) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => (sharp μ c κ hess hsa y).val)
    (continuous_subtype_val.comp (continuous_sharp μ c κ hess hsa hn)) 1
    (norm_sharp_le μ c κ hess hsa)

def delta : (liftModule (Z := Z) c).hilbert.adjointable :=
  ⟨Suspension.field (sharpFamily μ c κ hess hsa hn - operatorFamily μ c κ hess),
    Suspension.field (sharpFamily μ c κ hess hsa hn - operatorFamily μ c κ hess),
    Suspension.isAdjoint_field A.admissible.2.1
      (T := sharpFamily μ c κ hess hsa hn - operatorFamily μ c κ hess)
      (S := sharpFamily μ c κ hess hsa hn - operatorFamily μ c κ hess) fun y => by
        have h1 : c.E.hilbert.IsAdjoint (sharp μ c κ hess hsa y).val
            (sharp μ c κ hess hsa y).val := by
          have h := c.E.hilbert.isAdjoint_star (sharp μ c κ hess hsa y)
          rwa [(isSelfAdjoint_sharp μ c κ hess hsa y).star_eq] at h
        have h2 := isAdjoint_averaged μ c κ hess hsa y
        intro x z
        change c.E.hilbert.inner ((sharp μ c κ hess hsa y).val x - averaged μ c κ y x) z =
          c.E.hilbert.inner x ((sharp μ c κ hess hsa y).val z - averaged μ c κ y z)
        rw [← c.E.hilbert.inner_star z, sub_eq_add_neg, sub_eq_add_neg, c.E.hilbert.inner_add,
          c.E.hilbert.inner_add, star_add, c.E.hilbert.inner_star]
        refine congrArg₂ (· + ·) (h1 x z) ?_
        rw [← neg_one_smul ℂ (averaged μ c κ y x), ← neg_one_smul ℂ (averaged μ c κ y z),
          c.E.hilbert.inner_smul, c.E.hilbert.inner_smul, star_smul, c.E.hilbert.inner_star,
          h2 x z, star_neg, star_one]⟩

omit [T2Space G] in
theorem delta_mul_mem_compact (f : (spaceObj ℂ Z).alg.carrier) :
    (delta μ c κ hess hsa hn).val * liftRepresentation c f ∈
        (liftModule (Z := Z) c).hilbert.compactOperators ∧
      liftRepresentation c f * (delta μ c κ hess hsa hn).val ∈
        (liftModule (Z := Z) c).hilbert.compactOperators := by
  have hb (y : Z) : ‖(sharp μ c κ hess hsa y).val - averaged μ c κ y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(sharp μ c κ hess hsa y).val‖ ≤ 1 := norm_sharp_le μ c κ hess hsa y
    have h2 := (norm_averaged_le μ c κ hess y).trans hn
    linarith
  let F : C₀(Z, H₀ →L[ℂ] H₀) := Suspension.ofBound
    (fun y => (show C₀(Z, ℂ) from f) y • ((sharp μ c κ hess hsa y).val - averaged μ c κ y))
    ((show C₀(Z, ℂ) from f).continuous.smul
      ((continuous_subtype_val.comp (continuous_sharp μ c κ hess hsa hn)).sub
        (continuous_averaged μ c κ hess)))
    (show C₀(Z, ℂ) from f) 2 fun y => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  have hF : Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) F) ∈
      (liftModule (Z := Z) c).hilbert.compactOperators := by
    refine Suspension.field_mem_compact A.admissible.2.1 F fun y => ?_
    exact c.E.hilbert.compactOperators.smul_mem _ (sharp_sub_mem_compact μ c κ hess hsa y)
  have h1 : (delta μ c κ hess hsa hn).val * liftRepresentation c f =
      Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) F) := by
    refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
    change (sharp μ c κ hess hsa y).val ((show C₀(Z, ℂ) from f) y •
          (show C₀(Z, H₀) from v) y) -
        averaged μ c κ y ((show C₀(Z, ℂ) from f) y • (show C₀(Z, H₀) from v) y) =
      (show C₀(Z, ℂ) from f) y • ((sharp μ c κ hess hsa y).val ((show C₀(Z, H₀) from v) y) -
        averaged μ c κ y ((show C₀(Z, H₀) from v) y))
    rw [map_smul, map_smul, smul_sub]
  have h2 : liftRepresentation c f * (delta μ c κ hess hsa hn).val =
      Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) F) := by
    refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
    change (show C₀(Z, ℂ) from f) y • ((sharp μ c κ hess hsa y).val ((show C₀(Z, H₀) from v) y) -
        averaged μ c κ y ((show C₀(Z, H₀) from v) y)) =
      (show C₀(Z, ℂ) from f) y • ((sharp μ c κ hess hsa y).val ((show C₀(Z, H₀) from v) y) -
        averaged μ c κ y ((show C₀(Z, H₀) from v) y))
    rfl
  exact ⟨h1 ▸ hF, h2 ▸ hF⟩

omit [T2Space G] in
theorem delta_odd :
    liftGrading (Z := Z) c * delta μ c κ hess hsa hn =
      -(delta μ c κ hess hsa hn * liftGrading (Z := Z) c) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_)
  have h1 : c.grading.val * (sharp μ c κ hess hsa y).val =
      -((sharp μ c κ hess hsa y).val * c.grading.val) :=
    congrArg Subtype.val (grading_mul_sharp μ c κ hess hsa y)
  have h2 := grading_mul_averaged μ c κ hess y
  have h3 := DFunLike.congr_fun h1 ((show C₀(Z, H₀) from v) y)
  have h4 := DFunLike.congr_fun h2 ((show C₀(Z, H₀) from v) y)
  change c.grading.val ((sharp μ c κ hess hsa y).val ((show C₀(Z, H₀) from v) y)) =
    -((sharp μ c κ hess hsa y).val (c.grading.val ((show C₀(Z, H₀) from v) y))) at h3
  change c.grading.val (averaged μ c κ y ((show C₀(Z, H₀) from v) y)) =
    -(averaged μ c κ y (c.grading.val ((show C₀(Z, H₀) from v) y))) at h4
  change c.grading.val ((sharp μ c κ hess hsa y).val ((show C₀(Z, H₀) from v) y) -
      averaged μ c κ y ((show C₀(Z, H₀) from v) y)) =
    -((sharp μ c κ hess hsa y).val (c.grading.val ((show C₀(Z, H₀) from v) y)) -
      averaged μ c κ y (c.grading.val ((show C₀(Z, H₀) from v) y)))
  rw [map_sub, h3, h4]
  abel

def sharpClass : (spaceObj ℂ Z).Cycle (sectionObj (Y := Z) A) :=
  localPerturbationCycle (liftClass μ c κ hess hsa) (delta μ c κ hess hsa hn)
    (delta_odd μ c κ hess hsa hn)
    (fun f => (delta_mul_mem_compact μ c κ hess hsa hn f).2)
    fun f => (delta_mul_mem_compact μ c κ hess hsa hn f).1

theorem cls_sharpClass :
    cls (liftClass μ c κ hess hsa) = cls (sharpClass μ c κ hess hsa hn) :=
  localPerturbation_class _ _ _ _ _

omit [T2Space G] in
theorem sharpClass_operator_apply (v : C₀(Z, H₀)) (y : Z) :
    (show C₀(Z, H₀) from (sharpClass μ c κ hess hsa hn).operator.val v) y =
      (sharp μ c κ hess hsa y).val (v y) := by
  change averaged μ c κ y (v y) + ((sharp μ c κ hess hsa y).val (v y) - averaged μ c κ y (v y)) =
    (sharp μ c κ hess hsa y).val (v y)
  rw [add_sub_cancel]

end Bost.Criterion.GammaLift

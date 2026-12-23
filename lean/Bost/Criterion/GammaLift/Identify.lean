module

public import Bost.Criterion.GammaLift.Path
public import Bost.Criterion.GammaLift.SectionIso
public import Bost.KK.External.CategoryClass
public import Bost.KK.External.SpanningMap
public import Bost.KK.External.TensorCycleLaws

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External KK.External.TensorModel Analytic Statement LocallyCompact Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1)

local notation "Dz" => spaceObj (G := G) ℂ Z
local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)
local notation "D₀" => C₀(Z, P.obj.alg.carrier)

def averagedOperator : (liftModule (Z := Z) c).hilbert.adjointable :=
  ⟨Suspension.field (operatorFamily μ c κ hess - BoundedContinuousFunction.const Z c.operator.val),
    Suspension.field (operatorFamily μ c κ hess - BoundedContinuousFunction.const Z c.operator.val),
    Suspension.isAdjoint_field P.obj.admissible.2.1
      (T := operatorFamily μ c κ hess - BoundedContinuousFunction.const Z c.operator.val)
      (S := operatorFamily μ c κ hess - BoundedContinuousFunction.const Z c.operator.val)
      fun y x z => by
        have h1 := isAdjoint_averaged μ c κ hess hsa y x z
        have h2 : c.E.hilbert.IsAdjoint c.operator.val c.operator.val := by
          have h := c.E.hilbert.isAdjoint_star c.operator
          rwa [hsa] at h
        change c.E.hilbert.inner (averaged μ c κ y x - c.operator.val x) z =
          c.E.hilbert.inner x (averaged μ c κ y z - c.operator.val z)
        rw [← c.E.hilbert.inner_star z, sub_eq_add_neg, sub_eq_add_neg, c.E.hilbert.inner_add,
          c.E.hilbert.inner_add, star_add, c.E.hilbert.inner_star]
        refine congrArg₂ (· + ·) h1 ?_
        rw [← neg_one_smul ℂ (c.operator.val x), ← neg_one_smul ℂ (c.operator.val z),
          c.E.hilbert.inner_smul, c.E.hilbert.inner_smul, star_smul, c.E.hilbert.inner_star,
          h2 x z, star_neg, star_one]⟩

omit [T2Space G] in
theorem averagedOperator_apply (v : H₁) (y : Z) :
    (show H₁ from (averagedOperator μ P c κ hess hsa).val v) y =
      averaged μ c κ y (v y) - c.operator.val (v y) := rfl

omit [T2Space G] in
include hess in
theorem averagedOperator_compact (f : C₀(Z, ℂ))
    (T : (liftModule (Z := Z) c).hilbert.V →L[ℂ] (liftModule (Z := Z) c).hilbert.V)
    (hT : ∀ (v : H₁) (y : Z), (show H₁ from T v) y =
      f y • (c.operator.val (v y) - averaged μ c κ y (v y))) :
    T ∈ (liftModule (Z := Z) c).hilbert.compactOperators := by
  have hb (y : Z) : ‖c.operator.val - averaged μ c κ y‖ ≤ 2 * ‖c.operator.val‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_averaged_le μ c κ hess y
    change ‖c.operator.val‖ + ‖averaged μ c κ y‖ ≤ _
    linarith
  let F : C₀(Z, H₀ →L[ℂ] H₀) := Suspension.ofBound
    (fun y => f y • (c.operator.val - averaged μ c κ y))
    (f.continuous.smul (continuous_const.sub (continuous_averaged μ c κ hess))) f
    (2 * ‖c.operator.val‖) fun y => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  have he : T = Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) F) :=
    ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => hT v y
  rw [he]
  refine Suspension.field_mem_compact P.obj.admissible.2.1 F fun y => ?_
  refine c.E.hilbert.compactOperators.smul_mem _ ?_
  have h : c.operator.val - averaged μ c κ y = -averagedDefect μ c κ y := by
    rw [averaged, sub_add_cancel_left]
  change c.operator.val - averaged μ c κ y ∈ c.E.hilbert.compactOperators
  rw [h]
  exact neg_mem (averagedDefect_mem_compact μ c κ hess y)

omit [T2Space G] in
theorem averagedOperator_odd :
    liftGrading (Z := Z) c * -averagedOperator μ P c κ hess hsa =
      -(-averagedOperator μ P c κ hess hsa * liftGrading (Z := Z) c) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_)
  have h1 := DFunLike.congr_fun (grading_mul_averaged μ c κ hess y) ((show H₁ from v) y)
  have h2 := DFunLike.congr_fun (congrArg Subtype.val c.operator_odd) ((show H₁ from v) y)
  change c.grading.val (averaged μ c κ y ((show H₁ from v) y)) =
    -(averaged μ c κ y (c.grading.val ((show H₁ from v) y))) at h1
  change c.grading.val (c.operator.val ((show H₁ from v) y)) =
    -(c.operator.val (c.grading.val ((show H₁ from v) y))) at h2
  change c.grading.val (-(averaged μ c κ y ((show H₁ from v) y) -
      c.operator.val ((show H₁ from v) y))) =
    -(-(averaged μ c κ y (c.grading.val ((show H₁ from v) y)) -
      c.operator.val (c.grading.val ((show H₁ from v) y))))
  rw [map_neg, map_sub, h1, h2]
  abel

omit [T2Space G] in
theorem averagedOperator_compact_right (a : (Dz).alg.carrier) :
    (-averagedOperator μ P c κ hess hsa).val * liftRepresentation c a ∈
      (liftModule (Z := Z) c).hilbert.compactOperators :=
  averagedOperator_compact μ P c κ hess (show C₀(Z, ℂ) from a) _ fun v y => by
    change -(averaged μ c κ y ((show C₀(Z, ℂ) from a) y • v y) -
        c.operator.val ((show C₀(Z, ℂ) from a) y • v y)) =
      (show C₀(Z, ℂ) from a) y • (c.operator.val (v y) - averaged μ c κ y (v y))
    rw [map_smul, map_smul, neg_sub, smul_sub]

omit [T2Space G] in
theorem averagedOperator_compact_left (a : (Dz).alg.carrier) :
    liftRepresentation c a * (-averagedOperator μ P c κ hess hsa).val ∈
      (liftModule (Z := Z) c).hilbert.compactOperators :=
  averagedOperator_compact μ P c κ hess (show C₀(Z, ℂ) from a) _ fun v y => by
    change (show C₀(Z, ℂ) from a) y • -(averaged μ c κ y (v y) - c.operator.val (v y)) =
      (show C₀(Z, ℂ) from a) y • (c.operator.val (v y) - averaged μ c κ y (v y))
    rw [neg_sub]

def constantCycle : (Dz).Cycle (sectionObj (Y := Z) P.obj) :=
  Factorization.localPerturbationCycle (liftClass μ c κ hess hsa)
    (-averagedOperator μ P c κ hess hsa) (averagedOperator_odd μ P c κ hess hsa)
    (averagedOperator_compact_left μ P c κ hess hsa)
    (averagedOperator_compact_right μ P c κ hess hsa)

theorem cls_constantCycle :
    cls (liftClass μ c κ hess hsa) = cls (constantCycle μ P c κ hess hsa) :=
  Factorization.localPerturbation_class _ _ _ _ _

def constantField : H₁ →L[ℂ] H₁ := (constantCycle μ P c κ hess hsa).operator.val

omit [T2Space G] in
theorem constantField_apply (v : H₁) (y : Z) :
    constantField μ P c κ hess hsa v y = c.operator.val (v y) := by
  change averaged μ c κ y (v y) + -(averaged μ c κ y (v y) - c.operator.val (v y)) =
    c.operator.val (v y)
  rw [neg_sub, add_sub_cancel]

end Bost.Criterion.GammaLift

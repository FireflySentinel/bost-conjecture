module

public import Bost.Criterion.GammaLift.Module
public import Bost.Criterion.GammaLift.Properties
public import Bost.Criterion.Haar.Objects
public import Bost.TopSide.Cocompact

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  {A : Obj.{u} ℂ G} (c : (Obj.unit : Obj.{u} ℂ G).Cycle A) (κ : Weight (Y := Z) μ)
  (hess : Essential c) (hsa : star c.operator = c.operator)

local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)

def operatorFamily : BoundedContinuousFunction Z (H₀ →L[ℂ] H₀) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (averaged μ c κ) (continuous_averaged μ c κ hess)
    ‖c.operator.val‖ (norm_averaged_le μ c κ hess)

def liftModule : EquivariantHilbertModule (sectionAlgebra (Y := Z) A).action :=
  sectionModule (Y := Z) c.E

def liftOperator : (liftModule (Z := Z) c).hilbert.adjointable :=
  ⟨Suspension.field (operatorFamily μ c κ hess), Suspension.field (operatorFamily μ c κ hess),
    Suspension.isAdjoint_field A.admissible.2.1 fun y => isAdjoint_averaged μ c κ hess hsa y⟩

def liftGrading : (liftModule (Z := Z) c).hilbert.adjointable :=
  Suspension.constHom A.admissible.2.1 c.E.hilbert Z c.grading

def pointFamily (f : C₀(Z, ℂ)) : BoundedContinuousFunction Z (H₀ →L[ℂ] H₀) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => f y • (1 : H₀ →L[ℂ] H₀))
    (f.continuous.smul continuous_const) ‖f‖ fun y => by
      rw [norm_smul]
      exact (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm f.toBCF y)
        ContinuousLinearMap.norm_id_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

def liftRepresentation : (spaceObj ℂ Z).alg.carrier →ₙₐ[ℂ]
    ((liftModule (Z := Z) c).hilbert.V →L[ℂ] (liftModule (Z := Z) c).hilbert.V) where
  toFun f := Suspension.field (pointFamily c (show C₀(Z, ℂ) from f))
  map_smul' r f := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
    change (r * (show C₀(Z, ℂ) from f) y) • v y = r • (show C₀(Z, ℂ) from f) y • v y
    rw [mul_smul]
  map_zero' := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
    change (0 : ℂ) • v y = 0
    rw [zero_smul]
  map_add' f g := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
    change ((show C₀(Z, ℂ) from f) y + (show C₀(Z, ℂ) from g) y) • v y =
      (show C₀(Z, ℂ) from f) y • v y + (show C₀(Z, ℂ) from g) y • v y
    rw [add_smul]
  map_mul' f g := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
    change ((show C₀(Z, ℂ) from f) y * (show C₀(Z, ℂ) from g) y) • v y =
      (show C₀(Z, ℂ) from f) y • (show C₀(Z, ℂ) from g) y • v y
    rw [mul_smul]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem liftRepresentation_apply (f : C₀(Z, ℂ)) (v : H₁) (y : Z) :
    (show H₁ from liftRepresentation c f v) y = f y • v y := rfl

omit [T2Space G] in
theorem liftOperator_apply (v : H₁) (y : Z) :
    (show H₁ from (liftOperator μ c κ hess hsa).val v) y = averaged μ c κ y (v y) := rfl

omit [T2Space G] in
theorem isAdjoint_liftOperator :
    (liftModule (Z := Z) c).hilbert.IsAdjoint (liftOperator μ c κ hess hsa).val
      (liftOperator μ c κ hess hsa).val :=
  Suspension.isAdjoint_field A.admissible.2.1 (T := operatorFamily μ c κ hess)
    (S := operatorFamily μ c κ hess) fun y => isAdjoint_averaged μ c κ hess hsa y

def liftCycle : KasparovCycle (spaceObj ℂ Z).alg.action
    (sectionAlgebra (Y := Z) A).action where
  E := liftModule c
  countablyGenerated := Suspension.countablyGenerated A.admissible.2.1 c.countablyGenerated
  grading := liftGrading c
  grading_star := by
    change star (Suspension.constHom A.admissible.2.1 c.E.hilbert Z c.grading) =
      Suspension.constHom A.admissible.2.1 c.E.hilbert Z c.grading
    rw [← map_star, c.grading_star]
  grading_square := by
    change Suspension.constHom A.admissible.2.1 c.E.hilbert Z c.grading *
      Suspension.constHom A.admissible.2.1 c.E.hilbert Z c.grading = 1
    rw [← map_mul, c.grading_square, map_one]
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun v =>
    ZeroAtInftyContinuousMap.ext fun y => by
      change c.E.act g (c.grading.val (c.E.act g⁻¹ ((show H₁ from v) (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.grading.val ((show H₁ from v) y)
      rw [inv_inv, smul_inv_smul]
      exact congrArg (fun T : c.E.hilbert.adjointable => T.val ((show H₁ from v) y))
        (c.grading_equivariant g))
  representation := liftRepresentation c
  representation_star f x y := ZeroAtInftyContinuousMap.ext fun t => by
    change c.E.hilbert.inner ((show C₀(Z, ℂ) from f) t • (show H₁ from x) t) ((show H₁ from y) t) =
      c.E.hilbert.inner ((show H₁ from x) t)
        (star ((show C₀(Z, ℂ) from f) t) • (show H₁ from y) t)
    rw [c.E.hilbert.inner_smul_left, c.E.hilbert.inner_smul]
  representation_bound f := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => ?_
    change ‖Suspension.field (pointFamily c (show C₀(Z, ℂ) from f)) v‖ ≤ _
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg v))).mpr
      fun t => ?_
    change ‖(show C₀(Z, ℂ) from f) t • (show H₁ from v) t‖ ≤ ‖f‖ * ‖v‖
    rw [norm_smul]
    exact mul_le_mul
      (BoundedContinuousFunction.norm_coe_le_norm (show C₀(Z, ℂ) from f).toBCF t)
      (BoundedContinuousFunction.norm_coe_le_norm (show H₁ from v).toBCF t) (norm_nonneg _)
      (norm_nonneg f)
  representation_even f := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t =>
    map_smul c.grading.val _ _
  representation_equivariant g f := ContinuousLinearMap.ext fun v =>
    ZeroAtInftyContinuousMap.ext fun y => by
      change c.E.act g ((show C₀(Z, ℂ) from f) (g⁻¹ • y) •
          c.E.act g⁻¹ ((show H₁ from v) (g⁻¹⁻¹ • g⁻¹ • y))) =
        (show C₀(Z, ℂ) from f) (g⁻¹ • y) • (show H₁ from v) y
      rw [inv_inv, smul_inv_smul, map_smul, ← c.E.act_mul, mul_inv_cancel, c.E.act_one]
  operator := liftOperator μ c κ hess hsa
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun v =>
    ZeroAtInftyContinuousMap.ext fun y =>
      congrArg (fun T : H₀ →L[ℂ] H₀ => T ((show H₁ from v) y))
        (grading_mul_averaged μ c κ hess y))
  compact_commutator f := by
    have h : (liftOperator μ c κ hess hsa).val * liftRepresentation c f -
        liftRepresentation c f * (liftOperator μ c κ hess hsa).val = 0 := by
      refine sub_eq_zero.mpr (ContinuousLinearMap.ext fun v =>
        ZeroAtInftyContinuousMap.ext fun y => ?_)
      change averaged μ c κ y ((show C₀(Z, ℂ) from f) y • (show H₁ from v) y) =
        (show C₀(Z, ℂ) from f) y • averaged μ c κ y ((show H₁ from v) y)
      rw [map_smul]
    change _ - _ ∈ (liftModule (Z := Z) c).hilbert.compactOperators
    rw [h]
    exact zero_mem _
  compact_square f := by
    let F : C₀(Z, H₀ →L[ℂ] H₀) := Suspension.ofBound
      (fun y => (show C₀(Z, ℂ) from f) y • (averaged μ c κ y * averaged μ c κ y - 1))
      ((show C₀(Z, ℂ) from f).continuous.smul
        (((continuous_averaged μ c κ hess).mul (continuous_averaged μ c κ hess)).sub
          continuous_const))
      (show C₀(Z, ℂ) from f) (‖c.operator.val‖ * ‖c.operator.val‖ + 1) fun y => by
        rw [norm_smul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        refine add_le_add ((norm_mul_le _ _).trans ?_) ContinuousLinearMap.norm_id_le
        exact mul_le_mul (norm_averaged_le μ c κ hess y) (norm_averaged_le μ c κ hess y)
          (norm_nonneg _) (norm_nonneg _)
    have h : ((liftOperator μ c κ hess hsa).val * (liftOperator μ c κ hess hsa).val - 1) *
        liftRepresentation c f = Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) F) := by
      refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
      change averaged μ c κ y (averaged μ c κ y ((show C₀(Z, ℂ) from f) y • (show H₁ from v) y)) -
          (show C₀(Z, ℂ) from f) y • (show H₁ from v) y =
        (show C₀(Z, ℂ) from f) y •
          (averaged μ c κ y (averaged μ c κ y ((show H₁ from v) y)) - (show H₁ from v) y)
      rw [map_smul, map_smul, smul_sub]
    change _ ∈ (liftModule (Z := Z) c).hilbert.compactOperators
    rw [h]
    refine Suspension.field_mem_compact A.admissible.2.1 F fun y => ?_
    exact c.E.hilbert.compactOperators.smul_mem _
      (averaged_square_mem_compact μ c κ hess hsa y)
  compact_adjoint f := by
    have h : (star (liftOperator μ c κ hess hsa)).val = (liftOperator μ c κ hess hsa).val :=
      ((liftModule (Z := Z) c).hilbert.isAdjoint_star
        (liftOperator μ c κ hess hsa)).unique (isAdjoint_liftOperator μ c κ hess hsa)
    change _ ∈ (liftModule (Z := Z) c).hilbert.compactOperators
    rw [h, sub_self, zero_mul]
    exact zero_mem _
  compact_equivariance g f := by
    have h : (liftModule (Z := Z) c).translateMap g (liftOperator μ c κ hess hsa).val =
        (liftOperator μ c κ hess hsa).val := by
      refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
      change c.E.act g (averaged μ c κ (g⁻¹ • y)
          (c.E.act g⁻¹ ((show H₁ from v) (g⁻¹⁻¹ • g⁻¹ • y)))) = averaged μ c κ y ((show H₁ from v) y)
      rw [inv_inv, smul_inv_smul, ← c.E.translateMap_apply, translateMap_averaged μ c κ hess]
    change _ ∈ (liftModule (Z := Z) c).hilbert.compactOperators
    rw [h, sub_self, zero_mul]
    exact zero_mem _

end Bost.Criterion.GammaLift

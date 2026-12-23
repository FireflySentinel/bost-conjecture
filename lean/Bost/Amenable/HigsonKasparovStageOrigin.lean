module

public import Bost.Amenable.HigsonKasparovBasicSection
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovDualDiracMorphism
public import Bost.Amenable.HigsonKasparovVacuumSplit
public import Bost.Amenable.HigsonKasparovDeformationTensorL2
public import Bost.Amenable.HigsonKasparovAffineCenterDensity
public import Bost.Amenable.HigsonKasparovBottPointShift

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField Bost.Analytic

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

section PointAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Subsingleton E]

def pointOne : C₀(E, ℂ) :=
  ⟨⟨fun _ => 1, continuous_const⟩, by
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot⟩

def pointUnit : DeformationAlgebra E :=
  ⟨elementarySection pointOne pointOne, elementary_in_deformation _ _⟩

theorem evaluationZero_pointUnit (z : E × E) : evaluationZero (pointUnit (E := E)) z = 1 := by
  change (1 : ℂ) * 1 = 1
  exact one_mul 1

theorem evaluationTime_pointUnit (a : Time) : evaluationTime a (pointUnit (E := E)) = 1 := by
  change mulOp (pointOne (E := E)).toBCF *
    multiplier (scaleFunction (pointOne (E := E)).toBCF (a : ℝ)) = 1
  have h₁ : (pointOne (E := E)).toBCF = 1 := BoundedContinuousFunction.ext fun _ => rfl
  have h₂ : scaleFunction (1 : E →ᵇ ℂ) (a : ℝ) = 1 := BoundedContinuousFunction.ext fun _ => rfl
  rw [h₁, h₂, mulOp_one, multiplier_one, mul_one]

end PointAlgebra

section ZeroDimensional

variable {m : ℕ}

theorem subsingleton_realVec (hm : m = 0) : Subsingleton (RealVec m) := by
  subst hm
  infer_instance

theorem bottFunction_zeroDim (hm : m = 0) (g : C₀(ℝ, ℂ)) (x : StageSpace m) :
    bottFunction g x = g x.1 • (1 : SpinOps m) := by
  have := subsingleton_realVec hm
  have h₁ : x.2.1 = 0 := Subsingleton.elim _ _
  have h₂ : x.2.2 = 0 := Subsingleton.elim _ _
  have hp : spinParity m = 1 := by
    subst hm
    have h : par 0 = LinearMap.id := (fb 0).ext fun L => by
      rw [fb_apply, par_eK, Subsingleton.elim L ∅, Finset.card_empty, pow_zero, one_smul,
        LinearMap.id_apply]
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v
  have hr : bottRadius x = |x.1| := by
    rw [bottRadius, h₁, h₂, norm_zero]
    rw [zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hb : bottOp x = (x.1 : ℂ) • (1 : SpinOps m) := by
    have hc : complexPosition x.2.1 x.2.2 = 0 := by
      have : Subsingleton (Vec m) := by
        subst hm
        infer_instance
      exact Subsingleton.elim _ _
    have h₀ : clOp (0 : Vec m) = 0 := map_zero (clOpRealLinear m)
    rw [bottOp, hc, hp, h₀, add_zero]
  change bottSpectralEval x (g (bottRadius x), g (-bottRadius x)) = _
  rw [bottSpectralEval_apply]
  split_ifs with h
  · have hx : x.1 = 0 := abs_eq_zero.mp (hr ▸ h)
    rw [h, neg_zero, hx, Algebra.algebraMap_eq_smul_one]
  · rw [hb, hr]
    have hx : x.1 ≠ 0 := fun hx => h (by rw [hr, hx, abs_zero])
    have hsm (c : ℝ) : (c : ℝ) • ((x.1 : ℂ) • (1 : SpinOps m)) =
        ((c * x.1 : ℝ) : ℂ) • (1 : SpinOps m) := by
      match_scalars
      rw [Complex.coe_algebraMap]
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · have hp₀ : positiveSpectralPart |x.1| ((x.1 : ℂ) • (1 : SpinOps m)) = 0 := by
        rw [positiveSpectralPart, hsm, abs_of_neg hx',
          show (-x.1)⁻¹ * x.1 = -1 by field_simp]
        match_scalars
        ring
      rw [hp₀, zero_mul, zero_add, sub_zero, one_mul, Algebra.algebraMap_eq_smul_one,
        abs_of_neg hx', neg_neg]
    · have hp₁ : positiveSpectralPart |x.1| ((x.1 : ℂ) • (1 : SpinOps m)) = 1 := by
        rw [positiveSpectralPart, hsm, abs_of_pos hx', inv_mul_cancel₀ hx]
        match_scalars
        ring
      rw [hp₁, one_mul, sub_self, zero_mul, add_zero, Algebra.algebraMap_eq_smul_one,
        abs_of_pos hx']

end ZeroDimensional

section PointMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Subsingleton E] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I]

theorem pointUnit_mul_self : pointUnit (E := E) * pointUnit = pointUnit := by
  refine Subtype.ext (Prod.ext (ZeroAtInftyContinuousMap.ext fun z => ?_)
    (BoundedContinuousFunction.ext fun a => ?_))
  · change (1 * 1 : ℂ) * (1 * 1) = 1 * 1
    rw [one_mul, one_mul]
  · change evaluationTime a (pointUnit (E := E)) * evaluationTime a pointUnit =
      evaluationTime a pointUnit
    rw [evaluationTime_pointUnit, mul_one]

theorem star_pointUnit : star (pointUnit (E := E)) = pointUnit := by
  refine Subtype.ext (Prod.ext (ZeroAtInftyContinuousMap.ext fun z => ?_)
    (BoundedContinuousFunction.ext fun a => ?_))
  · change star (1 * 1 : ℂ) = 1 * 1
    rw [one_mul, star_one]
  · change star (evaluationTime a (pointUnit (E := E))) = evaluationTime a pointUnit
    rw [evaluationTime_pointUnit, star_one]

def pointMatrix : CStarMatrix I I (DeformationAlgebra E) :=
  CStarMatrix.ofMatrix fun _ _ => pointUnit

omit [DecidableEq I] in
theorem pointMatrix_mul_self :
    (pointMatrix : CStarMatrix I I (DeformationAlgebra E)) * pointMatrix = pointMatrix := by
  refine CStarMatrix.ext fun i j => ?_
  rw [CStarMatrix.mul_apply, Fintype.sum_subsingleton _ i]
  exact pointUnit_mul_self

omit [Fintype I] [DecidableEq I] [Subsingleton I] in
theorem star_pointMatrix :
    star (pointMatrix : CStarMatrix I I (DeformationAlgebra E)) = pointMatrix :=
  CStarMatrix.ext fun _ _ => star_pointUnit

end PointMatrix

section ProjectionLift

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]

def c0ProjectionHom (p : A) (hp : p * p = p) (hs : star p = p) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, A) where
  toFun g := scalarCoefficientSection g p
  map_smul' c g := ZeroAtInftyContinuousMap.ext fun t => by
    change (c * g t) • p = c • g t • p
    rw [mul_smul]
  map_zero' := ZeroAtInftyContinuousMap.ext fun t => by
    change (0 : ℂ) • p = 0
    rw [zero_smul]
  map_add' g g' := ZeroAtInftyContinuousMap.ext fun t => by
    change (g t + g' t) • p = g t • p + g' t • p
    rw [add_smul]
  map_mul' g g' := ZeroAtInftyContinuousMap.ext fun t => by
    change (g t * g' t) • p = (g t • p) * (g' t • p)
    rw [smul_mul_smul_comm, hp]
  map_star' g := ZeroAtInftyContinuousMap.ext fun t => by
    change star (g t) • p = star (g t • p)
    rw [star_smul, hs]

end ProjectionLift

section OriginLift

variable {m : ℕ}

def originLift (hm : m = 0) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m) :=
  have := subsingleton_realVec hm
  have : Subsingleton (StageMatrixIndex m) := by
    subst hm
    infer_instance
  c0ProjectionHom pointMatrix pointMatrix_mul_self star_pointMatrix

theorem originLift_apply (hm : m = 0) (g : C₀(ℝ, ℂ)) (t : ℝ) :
    originLift hm g t =
      g t • (CStarMatrix.ofMatrix fun _ _ =>
        have := subsingleton_realVec hm
        pointUnit) := rfl

end OriginLift

section OriginEvaluations

variable {m : ℕ} (hm : m = 0)

theorem deformationStagePositive_originLift (a : Time) (g : C₀(ℝ, ℂ)) :
    deformationStagePositive m a (originLift hm g) =
      scalarCoefficientSection g
        (1 : DeformationSpinor m →L[ℂ] DeformationSpinor m) := by
  have := subsingleton_realVec hm
  have : Subsingleton (StageMatrixIndex m) := by
    subst hm
    infer_instance
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  have h : CStarMatrix.mapₙₐ (n := StageMatrixIndex m) (evaluationTime (E := RealVec m) a)
      (pointMatrix : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m)
        (DeformationAlgebra (RealVec m))) = 1 := by
    refine CStarMatrix.ext fun i j => ?_
    change evaluationTime a (pointUnit (E := RealVec m)) = _
    rw [evaluationTime_pointUnit, Subsingleton.elim j i, CStarMatrix.one_apply_eq]
  change (matrixOperatorEquiv (I := StageMatrixIndex m) (V := Deformation.L2 (RealVec m)))
    (CStarMatrix.mapₙₐ (evaluationTime (E := RealVec m) a) (g t • pointMatrix)) =
    g t • (1 : DeformationSpinor m →L[ℂ] DeformationSpinor m)
  rw [map_smul, h, map_smul, map_one]

theorem originLift_entry (g : C₀(ℝ, ℂ)) (t : ℝ) (i j : StageMatrixIndex m) :
    originLift hm g t i j =
      g t • (have := subsingleton_realVec hm
        pointUnit) := rfl

theorem evaluationZero_originLift (g : C₀(ℝ, ℂ)) (t : ℝ) (z : RealVec m × RealVec m)
    (i j : StageMatrixIndex m) : evaluationZero (originLift hm g t i j) z = g t := by
  have := subsingleton_realVec hm
  rw [originLift_entry, map_smul, ZeroAtInftyContinuousMap.smul_apply, evaluationZero_pointUnit,
    smul_eq_mul, mul_one]

include hm in
theorem cstarMatrix_const_eq_smul_one (c : ℂ) :
    (CStarMatrix.ofMatrix fun _ _ => c :
        CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ) = c • 1 := by
  have : Subsingleton (StageMatrixIndex m) := by
    subst hm
    infer_instance
  refine CStarMatrix.ext fun i j => ?_
  rw [Subsingleton.elim j i]
  change c = c * (1 : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ) i i
  rw [CStarMatrix.one_apply_eq, mul_one]

theorem deformationStageZero_originLift (g : C₀(ℝ, ℂ)) :
    deformationStageZero m (originLift hm g) = bottFunction g := by
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  refine (deformationStageZero_apply (originLift hm g) x).trans ?_
  simp only [evaluationZero_originLift]
  rw [cstarMatrix_const_eq_smul_one hm, map_smul, map_one]
  exact (bottFunction_zeroDim hm g x).symm

end OriginEvaluations

end Bost.Amenable.HigsonKasparov

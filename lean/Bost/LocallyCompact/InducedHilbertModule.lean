module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open Filter Topology ContinuousLinearMap ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic.HilbertModule


variable {𝕜 B X : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [CompleteSpace B] [TopologicalSpace X] [DiscreteTopology X]
    (M : HilbertModule 𝕜 B)

instance sectionStarModule [StarModule 𝕜 B] : StarModule 𝕜 C₀(X, B) where
  star_smul r f := ZeroAtInftyContinuousMap.ext fun x => star_smul r (f x)

def sectionOfNormBound {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : X → V) (r : C₀(X, W)) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖r x‖) : C₀(X, V) where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have ht : Tendsto (fun x : X => r x) (cocompact X) (𝓝 (0 : W)) := zero_at_infty r
    have hr : Tendsto (fun x => C * ‖r x‖) (cocompact X) (𝓝 0) := by
      simpa only [mul_zero, norm_zero, Function.comp_apply] using (tendsto_const_nhds (x := C)).mul
        (continuous_norm.continuousAt.tendsto.comp ht)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hr).2 ε hε] with x hx
    rw [dist_zero_right]
    exact (h x).trans_lt hx

def inducedSectionInner (v w : C₀(X, M.V)) : C₀(X, B) :=
  sectionOfNormBound (fun x => M.inner (v x) (w x)) w ‖v‖ fun x =>
    (M.inner_bound _ _).trans (mul_le_mul_of_nonneg_right (v.toBCF.norm_coe_le_norm x) (norm_nonneg _))

omit [CompleteSpace B] in
@[simp] theorem inducedSectionInner_apply (v w : C₀(X, M.V)) (x : X) :
    M.inducedSectionInner v w x = M.inner (v x) (w x) := rfl

omit [CompleteSpace B] in
theorem inducedSectionInner_norm_le (v w : C₀(X, M.V)) : ‖M.inducedSectionInner v w‖ ≤ ‖v‖ * ‖w‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg v) (norm_nonneg w))).mpr fun x =>
    (M.inner_bound (v x) (w x)).trans
      (mul_le_mul (v.toBCF.norm_coe_le_norm x) (w.toBCF.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace B] in
theorem inducedSectionInner_norm_self (v : C₀(X, M.V)) : ‖M.inducedSectionInner v v‖ = ‖v‖ ^ 2 := by
  refine le_antisymm ((M.inducedSectionInner_norm_le v v).trans_eq (pow_two _).symm) ?_
  have h : ‖v‖ ≤ Real.sqrt ‖M.inducedSectionInner v v‖ :=
    (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun x => by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (norm_nonneg _), ← M.inner_norm]
      exact (M.inducedSectionInner v v).toBCF.norm_coe_le_norm x
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq (Real.sq_sqrt (norm_nonneg _))

omit [CompleteSpace B] in
theorem inducedSectionInner_positive (v : C₀(X, M.V)) :
    ∃ b : C₀(X, B), M.inducedSectionInner v v = star b * b := by
  choose b hb using fun x : X => M.inner_positive (v x)
  have he (x : X) : ‖b x‖ = ‖v x‖ := by
    have h := M.inner_norm (v x)
    rw [hb x, CStarRing.norm_star_mul_self, ← pow_two] at h
    nlinarith [norm_nonneg (b x), norm_nonneg (v x)]
  let z : C₀(X, B) := sectionOfNormBound b v 1 (fun x => by rw [one_mul, he])
  refine ⟨z, ?_⟩
  ext x
  exact hb x

def inducedSectionRight (b : C₀(X, B)) (v : C₀(X, M.V)) : C₀(X, M.V) :=
  sectionOfNormBound (fun x => M.right (b x) (v x)) v ‖b‖ fun x =>
    (M.right_bound _ _).trans (mul_le_mul_of_nonneg_right (b.toBCF.norm_coe_le_norm x) (norm_nonneg _))

omit [CompleteSpace B] in
@[simp] theorem inducedSectionRight_apply (b : C₀(X, B)) (v : C₀(X, M.V)) (x : X) :
    M.inducedSectionRight b v x = M.right (b x) (v x) := rfl

omit [CompleteSpace B] in
theorem inducedSectionRight_norm (b : C₀(X, B)) (v : C₀(X, M.V)) :
    ‖M.inducedSectionRight b v‖ ≤ ‖b‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x =>
    (M.right_bound (b x) (v x)).trans
      (mul_le_mul (b.toBCF.norm_coe_le_norm x) (v.toBCF.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

def inducedSectionRightOn (b : C₀(X, B)) : C₀(X, M.V) →L[𝕜] C₀(X, M.V) :=
  ({ toFun := M.inducedSectionRight b
     map_add' v w := ZeroAtInftyContinuousMap.ext fun x => map_add (M.right (b x)) (v x) (w x)
     map_smul' r v := ZeroAtInftyContinuousMap.ext fun x => map_smul (M.right (b x)) r (v x) } :
    C₀(X, M.V) →ₗ[𝕜] C₀(X, M.V)).mkContinuous ‖b‖ (M.inducedSectionRight_norm b)

def inducedSectionRightCLM : C₀(X, B) →L[𝕜] (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) := by
  let F : C₀(X, B) →ₗ[𝕜] (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) :=
    { toFun := M.inducedSectionRightOn
      map_add' b c := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x =>
        DFunLike.congr_fun (map_add M.right (b x) (c x)) (v x)
      map_smul' r b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x =>
        DFunLike.congr_fun (map_smul M.right r (b x)) (v x) }
  refine LinearMap.mkContinuous (E := C₀(X, B)) (F := C₀(X, M.V) →L[𝕜] C₀(X, M.V)) F 1 fun b => ?_
  rw [one_mul]
  change ‖M.inducedSectionRightOn b‖ ≤ ‖b‖
  exact ContinuousLinearMap.opNorm_le_bound (M.inducedSectionRightOn b) (norm_nonneg b) (M.inducedSectionRight_norm b)

omit [CompleteSpace B] in
theorem inducedSectionRightCLM_apply (b : C₀(X, B)) (v : C₀(X, M.V)) (x : X) :
    M.inducedSectionRightCLM b v x = M.right (b x) (v x) := rfl

abbrev inducedSectionHilbertModule : HilbertModule 𝕜 C₀(X, B) where
  V := C₀(X, M.V)
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := M.inducedSectionRightCLM
  right_mul b c v := by
    ext x
    simp only [inducedSectionRightCLM_apply, ZeroAtInftyContinuousMap.mul_apply, M.right_mul]
  right_bound b v := by
    change ‖M.inducedSectionRight b v‖ ≤ ‖b‖ * ‖v‖
    exact M.inducedSectionRight_norm b v
  inner := M.inducedSectionInner
  inner_add u v w := ZeroAtInftyContinuousMap.ext fun x => M.inner_add (u x) (v x) (w x)
  inner_smul r v w := ZeroAtInftyContinuousMap.ext fun x => M.inner_smul r (v x) (w x)
  inner_right v w b := ZeroAtInftyContinuousMap.ext fun x => by
    simp only [inducedSectionInner_apply, inducedSectionRightCLM_apply, ZeroAtInftyContinuousMap.mul_apply, M.inner_right]
  inner_star v w := ZeroAtInftyContinuousMap.ext fun x => M.inner_star (v x) (w x)
  inner_positive := M.inducedSectionInner_positive
  inner_norm := M.inducedSectionInner_norm_self
  inner_bound := M.inducedSectionInner_norm_le

omit [CompleteSpace B] in
@[simp] theorem inducedSectionHilbertModule_right (b : C₀(X, B)) (v : C₀(X, M.V)) (x : X) :
    (M.inducedSectionHilbertModule.right b v) x = M.right (b x) (v x) :=
  M.inducedSectionRightCLM_apply b v x

omit [CompleteSpace B] in
@[simp] theorem inducedSectionHilbertModule_inner (v w : C₀(X, M.V)) (x : X) :
    (M.inducedSectionHilbertModule.inner v w) x = M.inner (v x) (w x) := rfl

instance inducedSectionAdjointableStarRing [StarModule 𝕜 B] :
    StarRing (M.inducedSectionHilbertModule (X := X)).adjointable :=
  (M.inducedSectionHilbertModule (X := X)).instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable

end Bost.Analytic.HilbertModule

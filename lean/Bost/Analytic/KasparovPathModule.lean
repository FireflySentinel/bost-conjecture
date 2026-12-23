module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Topology.ContinuousMap.StarOrdered

@[expose] public section

noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

variable {J : Type*} [TopologicalSpace J] [CompactSpace J]

def sectionInner (x y : C(J, M.V)) : C(J, B) :=
  ⟨fun t => M.inner (x t) (y t), M.continuous_pairing.comp (x.continuous.prodMk y.continuous)⟩

omit [PartialOrder B] [StarOrderedRing B] [CompactSpace J] in
@[simp] theorem sectionInner_apply (x y : C(J, M.V)) (t : J) :
    M.sectionInner x y t = M.inner (x t) (y t) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem sectionInner_norm_le (x y : C(J, M.V)) : ‖M.sectionInner x y‖ ≤ ‖x‖ * ‖y‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun t =>
    (M.inner_bound (x t) (y t)).trans
      (mul_le_mul (x.norm_coe_le_norm t) (y.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

omit [PartialOrder B] [StarOrderedRing B] in
theorem sectionInner_norm_self (x : C(J, M.V)) : ‖M.sectionInner x x‖ = ‖x‖ ^ 2 := by
  refine le_antisymm ((M.sectionInner_norm_le x x).trans_eq (pow_two _).symm) ?_
  have hb : ‖x‖ ≤ Real.sqrt ‖M.sectionInner x x‖ := (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (norm_nonneg _), ← M.inner_norm]
    exact (M.sectionInner x x).norm_coe_le_norm t
  exact (pow_le_pow_left₀ (norm_nonneg _) hb _).trans_eq (Real.sq_sqrt (norm_nonneg _))

def sectionRightFun (b : C(J, B)) (x : C(J, M.V)) : C(J, M.V) :=
  ⟨fun t => M.right (b t) (x t), (M.right.continuous.comp b.continuous).clm_apply x.continuous⟩

omit [PartialOrder B] [StarOrderedRing B] [CompactSpace J] in
@[simp] theorem sectionRightFun_apply (b : C(J, B)) (x : C(J, M.V)) (t : J) :
    M.sectionRightFun b x t = M.right (b t) (x t) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem sectionRight_norm (b : C(J, B)) (x : C(J, M.V)) :
    ‖M.sectionRightFun b x‖ ≤ ‖b‖ * ‖x‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t =>
    (M.right_bound (b t) (x t)).trans
      (mul_le_mul (b.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def sectionRightOn (b : C(J, B)) : C(J, M.V) →L[ℂ] C(J, M.V) :=
  ({ toFun := M.sectionRightFun b
     map_add' x y := ContinuousMap.ext fun t => map_add (M.right (b t)) (x t) (y t)
     map_smul' r x := ContinuousMap.ext fun t => map_smul (M.right (b t)) r (x t) } :
       C(J, M.V) →ₗ[ℂ] C(J, M.V)).mkContinuous ‖b‖ (M.sectionRight_norm b)

def sectionRight : C(J, B) →L[ℂ] (C(J, M.V) →L[ℂ] C(J, M.V)) :=
  ({ toFun := M.sectionRightOn
     map_add' b d := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
       DFunLike.congr_fun (map_add M.right (b t) (d t)) (x t)
     map_smul' r b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
       DFunLike.congr_fun (map_smul M.right r (b t)) (x t) } :
    C(J, B) →ₗ[ℂ] (C(J, M.V) →L[ℂ] C(J, M.V))).mkContinuous 1 fun b => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (M.sectionRight_norm b)

abbrev sectionHilbertModule [StarOrderedRing C(J, B)] : HilbertModule ℂ C(J, B) where
  V := C(J, M.V)
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := M.sectionRight
  right_mul b d x := ContinuousMap.ext fun t => M.right_mul (b t) (d t) (x t)
  right_bound := M.sectionRight_norm
  inner := M.sectionInner
  inner_add x y z := ContinuousMap.ext fun t => M.inner_add (x t) (y t) (z t)
  inner_smul r x y := ContinuousMap.ext fun t => M.inner_smul r (x t) (y t)
  inner_right x y b := ContinuousMap.ext fun t => M.inner_right (x t) (y t) (b t)
  inner_star x y := ContinuousMap.ext fun t => M.inner_star (x t) (y t)
  inner_positive x := by
    let : NonUnitalContinuousFunctionalCalculus ℝ C(J, B) IsSelfAdjoint :=
      IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
    let : NonnegSpectrumClass ℝ C(J, B) := CStarAlgebra.instNonnegSpectrumClass'
    apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    intro t
    obtain ⟨b, hb⟩ := M.inner_positive (x t)
    change 0 ≤ M.inner (x t) (x t)
    rw [hb]
    exact star_mul_self_nonneg _
  inner_norm := M.sectionInner_norm_self
  inner_bound := M.sectionInner_norm_le

end Bost.Analytic.HilbertModule

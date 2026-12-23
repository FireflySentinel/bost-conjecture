module

public import Bost.Analytic.InternalTensorCompletion

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "S" => c.separatedTensor hunit M
local notation "T" => c.completedTensor hunit M

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem pairing_right_sep (p q : S) (b : C) :
    c.separatedPairing hunit M p (c.separatedRight hunit M b q) = c.separatedPairing hunit M p q * b := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [c.separatedRight_mk, c.separatedPairing_mk, c.internalPairing_right]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem pairing_star_sep (p q : S) :
    star (c.separatedPairing hunit M p q) = c.separatedPairing hunit M q p := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [c.separatedPairing_mk, c.internalPairing_star]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem pairing_right_sep_left (p q : S) (b : C) :
    c.separatedPairing hunit M (c.separatedRight hunit M b p) q = star b * c.separatedPairing hunit M p q := by
  rw [← c.pairing_star_sep hunit M q _, c.pairing_right_sep, star_mul, c.pairing_star_sep]

private theorem norm_pairing_sep (p : S) : ‖c.separatedPairing hunit M p p‖ = ‖p‖ ^ 2 :=
  (CStarModule.norm_sq_eq (A := Cᵐᵒᵖ) (x := p)).symm

theorem norm_right_sep (b : C) (p : S) : ‖c.separatedRight hunit M b p‖ ≤ ‖b‖ * ‖p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ‖star b * c.separatedPairing hunit M p p * b‖ := by
      rw [← c.norm_pairing_sep, c.pairing_right_sep, c.pairing_right_sep_left]
    _ ≤ ‖b‖ * ‖p‖ ^ 2 * ‖b‖ := by
      calc
        _ ≤ ‖star b * c.separatedPairing hunit M p p‖ * ‖b‖ := norm_mul_le _ _
        _ ≤ ‖star b‖ * ‖c.separatedPairing hunit M p p‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = _ := by rw [norm_star, c.norm_pairing_sep]
    _ = (‖b‖ * ‖p‖) ^ 2 := by ring

def completedRightOn (b : C) : T →L[ℂ] T :=
  ((c.tensorInclusion hunit M).comp
    ((c.separatedRight hunit M b).mkContinuous ‖b‖ (c.norm_right_sep hunit M b))).extend
      (c.tensorInclusion hunit M)

@[simp] theorem completedRightOn_coe (b : C) (p : S) :
    c.completedRightOn hunit M b (p : T) = (c.separatedRight hunit M b p : T) :=
  ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
    (c.isUniformInducing_tensorInclusion hunit M) p

theorem norm_completedRightOn_le (b : C) : ‖c.completedRightOn hunit M b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  refine isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_le (c.completedRightOn hunit M b).continuous.norm
      (continuous_const.mul continuous_norm)) (fun p => ?_)
  change ‖c.completedRightOn hunit M b (p : T)‖ ≤ ‖b‖ * ‖(p : T)‖
  rw [c.completedRightOn_coe, Completion.norm_coe, Completion.norm_coe]
  exact c.norm_right_sep hunit M b p

theorem completedRightOn_unique (P Q : T →L[ℂ] T) (h : ∀ p : S, P (p : T) = Q (p : T)) : P = Q :=
  ContinuousLinearMap.ext (isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_eq P.continuous Q.continuous) h)

def completedRight : C →L[ℂ] (T →L[ℂ] T) :=
  ({ toFun := c.completedRightOn hunit M
     map_add' b d := by
       refine c.completedRightOn_unique hunit M _ _ fun p => ?_
       change c.completedRightOn hunit M (b + d) (p : T) =
         c.completedRightOn hunit M b (p : T) + c.completedRightOn hunit M d (p : T)
       simp only [c.completedRightOn_coe, ← Completion.coe_add]
       congr 1
       induction p using Submodule.Quotient.induction_on with | _ p =>
       simp only [c.separatedRight_mk, c.internalRight_add]
       rfl
     map_smul' r b := by
       refine c.completedRightOn_unique hunit M _ _ fun p => ?_
       change c.completedRightOn hunit M (r • b) (p : T) = r • c.completedRightOn hunit M b (p : T)
       simp only [c.completedRightOn_coe, ← Completion.coe_smul]
       congr 1
       induction p using Submodule.Quotient.induction_on with | _ p =>
       simp only [c.separatedRight_mk, c.internalRight_smul]
       rfl } : C →ₗ[ℂ] (T →L[ℂ] T)).mkContinuous 1 fun b =>
    (c.norm_completedRightOn_le hunit M b).trans_eq (one_mul _).symm

theorem completedRight_mul (b d : C) (p : T) :
    c.completedRightOn hunit M (b * d) p = c.completedRightOn hunit M d (c.completedRightOn hunit M b p) := by
  refine isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_eq (c.completedRightOn hunit M (b * d)).continuous
      ((c.completedRightOn hunit M d).continuous.comp (c.completedRightOn hunit M b).continuous)) (fun p => ?_) p
  change c.completedRightOn hunit M (b * d) (p : T) =
    c.completedRightOn hunit M d (c.completedRightOn hunit M b (p : T))
  simp only [c.completedRightOn_coe]
  congr 1
  induction p using Submodule.Quotient.induction_on with | _ p =>
  simp only [c.separatedRight_mk, c.internalRight_mul, LinearMap.comp_apply]

theorem completedPairing_right (p q : T) (b : C) :
    c.completedPairing hunit M p (c.completedRightOn hunit M b q) = c.completedPairing hunit M p q * b := by
  let Q := ⋂ y : T, {x : T | c.completedPairing hunit M x (c.completedRightOn hunit M b y) =
    c.completedPairing hunit M x y * b}
  have hclosed : IsClosed Q := isClosed_iInter fun y : T => isClosed_eq
    ((c.completedPairing hunit M).continuous.clm_apply continuous_const)
    (((c.completedPairing hunit M).continuous.clm_apply continuous_const).mul continuous_const)
  have hm : p ∈ Q := isClosed_property (c.dense_tensorInclusion hunit M) hclosed (fun x => by
    apply Set.mem_iInter.mpr
    intro y
    refine isClosed_property (c.dense_tensorInclusion hunit M)
      (isClosed_eq ((c.completedPairing hunit M (x : T)).continuous.comp
        (c.completedRightOn hunit M b).continuous)
          ((c.completedPairing hunit M (x : T)).continuous.mul continuous_const)) (fun z => ?_) y
    change c.completedPairing hunit M (x : T) (c.completedRightOn hunit M b (z : T)) =
      c.completedPairing hunit M (x : T) (z : T) * b
    simp only [c.completedRightOn_coe, c.completedPairing_coe, c.pairing_right_sep]) p
  exact Set.mem_iInter.mp hm q

def internalTensorHilbertModule : HilbertModule ℂ C where
  V := T
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := c.completedRight hunit M
  right_mul := c.completedRight_mul hunit M
  right_bound b p := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (c.norm_completedRightOn_le hunit M b) (norm_nonneg p))
  inner p q := c.completedPairing hunit M p q
  inner_add p := map_add (c.completedPairing hunit M p)
  inner_smul r p := map_smul (c.completedPairing hunit M p) r
  inner_right := c.completedPairing_right hunit M
  inner_star := c.completedPairing_star hunit M
  inner_positive p := by
    let : NonUnitalContinuousFunctionalCalculus ℝ C IsSelfAdjoint :=
      IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
    let : NonnegSpectrumClass ℝ C := CStarAlgebra.instNonnegSpectrumClass'
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (c.completedPairing_nonneg hunit M p)
  inner_norm := c.completedPairing_norm_self hunit M
  inner_bound := c.completedPairing_norm_le hunit M

end Bost.Analytic.KasparovCycle

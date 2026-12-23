module

public import Bost.Analytic.InternalTensorSeparated
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap
open scoped Topology

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "S" => c.separatedTensor hunit M

abbrev completedTensor := Completion S

local notation "T" => c.completedTensor hunit M

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem separatedPairing_add (p q r : S) :
    c.separatedPairing hunit M p (q + r) =
      c.separatedPairing hunit M p q + c.separatedPairing hunit M p r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change c.separatedPairing hunit M (Submodule.Quotient.mk p) (Submodule.Quotient.mk (q + r)) = _
  simp only [c.separatedPairing_mk, c.internalPairing_add_right]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem separatedPairing_smul (a : ℂ) (p q : S) :
    c.separatedPairing hunit M p (a • q) = a • c.separatedPairing hunit M p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change c.separatedPairing hunit M (Submodule.Quotient.mk p) (Submodule.Quotient.mk (a • q)) = _
  simp only [c.separatedPairing_mk, c.internalPairing_smul_right]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem separatedPairing_add_left (p q r : S) :
    c.separatedPairing hunit M (p + q) r =
      c.separatedPairing hunit M p r + c.separatedPairing hunit M q r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change c.separatedPairing hunit M (Submodule.Quotient.mk (p + q)) (Submodule.Quotient.mk r) = _
  simp only [c.separatedPairing_mk, c.internalPairing_add_left]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem separatedPairing_smul_left (a : ℂ) (p q : S) :
    c.separatedPairing hunit M (a • p) q = star a • c.separatedPairing hunit M p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change c.separatedPairing hunit M (Submodule.Quotient.mk (a • p)) (Submodule.Quotient.mk q) = _
  simp only [c.separatedPairing_mk, c.internalPairing_smul_left]

theorem separatedPairing_norm (p q : S) : ‖c.separatedPairing hunit M p q‖ ≤ ‖p‖ * ‖q‖ :=
  CStarModule.norm_inner_le (A := Cᵐᵒᵖ) S

def separatedPairingCLM (p : S) : S →L[ℂ] C :=
  ({ toFun := c.separatedPairing hunit M p
     map_add' := c.separatedPairing_add hunit M p
     map_smul' a q := c.separatedPairing_smul hunit M a p q } : S →ₗ[ℂ] C).mkContinuous
    ‖p‖ (c.separatedPairing_norm hunit M p)

def tensorInclusion : S →L[ℂ] T := Completion.toComplL

theorem dense_tensorInclusion : DenseRange (c.tensorInclusion hunit M) := Completion.denseRange_coe

theorem isUniformInducing_tensorInclusion : IsUniformInducing (c.tensorInclusion hunit M) :=
  Completion.isUniformInducing_coe S

def innerOn (p : S) : T →L[ℂ] C :=
  (c.separatedPairingCLM hunit M p).extend (c.tensorInclusion hunit M)

@[simp] theorem innerOn_coe (p q : S) :
    c.innerOn hunit M p (q : T) = c.separatedPairing hunit M p q :=
  ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
    (c.isUniformInducing_tensorInclusion hunit M) q

theorem norm_innerOn_le (p : S) : ‖c.innerOn hunit M p‖ ≤ ‖p‖ := by
  have h := (c.separatedPairingCLM hunit M p).opNorm_extend_le (N := 1) (c.dense_tensorInclusion hunit M)
    (fun x => by simp [tensorInclusion, Completion.norm_coe])
  refine (by simpa only [innerOn, NNReal.coe_one, one_mul] using h : ‖c.innerOn hunit M p‖ ≤ _).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (c.separatedPairing_norm hunit M p)

def innerOnCLM : S →SL[starRingEnd ℂ] (T →L[ℂ] C) :=
  ({ toFun := c.innerOn hunit M
     map_add' p q := by
       apply ContinuousLinearMap.ext
       refine isClosed_property (c.dense_tensorInclusion hunit M)
         (isClosed_eq (c.innerOn hunit M (p + q)).continuous
           ((c.innerOn hunit M p + c.innerOn hunit M q).continuous)) (fun z => ?_)
       change c.innerOn hunit M (p + q) (z : T) = c.innerOn hunit M p (z : T) + c.innerOn hunit M q (z : T)
       rw [c.innerOn_coe, c.innerOn_coe, c.innerOn_coe, c.separatedPairing_add_left]
     map_smul' a p := by
       apply ContinuousLinearMap.ext
       refine isClosed_property (c.dense_tensorInclusion hunit M)
         (isClosed_eq (c.innerOn hunit M (a • p)).continuous
           ((star a • c.innerOn hunit M p).continuous)) (fun z => ?_)
       change c.innerOn hunit M (a • p) (z : T) = star a • c.innerOn hunit M p (z : T)
       rw [c.innerOn_coe, c.innerOn_coe, c.separatedPairing_smul_left] } :
    S →ₛₗ[starRingEnd ℂ] (T →L[ℂ] C)).mkContinuous 1 fun p =>
    (c.norm_innerOn_le hunit M p).trans_eq (one_mul _).symm

private theorem completeContinuousMaps (V D : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] : CompleteSpace (V →L[ℂ] D) :=
  ContinuousLinearMap.instCompleteSpace

local instance : CompleteSpace (T →L[ℂ] C) := completeContinuousMaps T C

def completedPairing : T →SL[starRingEnd ℂ] (T →L[ℂ] C) :=
  (c.innerOnCLM hunit M).extend (c.tensorInclusion hunit M)

@[simp] theorem completedPairing_coe (p q : S) :
    c.completedPairing hunit M (p : T) (q : T) = c.separatedPairing hunit M p q := by
  change (c.innerOnCLM hunit M).extend (c.tensorInclusion hunit M) ((c.tensorInclusion hunit M) p) _ = _
  rw [ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
    (c.isUniformInducing_tensorInclusion hunit M)]
  exact c.innerOn_coe hunit M p q

private theorem continuous_completedPairing_diag :
    Continuous fun p : T => c.completedPairing hunit M p p :=
  (c.completedPairing hunit M).continuous.clm_apply continuous_id

theorem completedPairing_norm_self (p : T) : ‖c.completedPairing hunit M p p‖ = ‖p‖ ^ 2 := by
  refine isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_eq (c.continuous_completedPairing_diag hunit M).norm (continuous_norm.pow 2)) (fun x => ?_) p
  change ‖c.completedPairing hunit M (x : T) (x : T)‖ = ‖(x : T)‖ ^ 2
  rw [c.completedPairing_coe, Completion.norm_coe]
  exact (CStarModule.norm_sq_eq (A := Cᵐᵒᵖ) (x := x)).symm

theorem completedPairing_nonneg (p : T) : 0 ≤ c.completedPairing hunit M p p := by
  refine isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_le continuous_const (c.continuous_completedPairing_diag hunit M)) (fun x => ?_) p
  change 0 ≤ c.completedPairing hunit M (x : T) (x : T)
  rw [c.completedPairing_coe]
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [c.separatedPairing_mk]
  exact c.internalPairing_nonneg hunit M x

theorem completedPairing_star (p q : T) :
    star (c.completedPairing hunit M p q) = c.completedPairing hunit M q p := by
  let Q := ⋂ y : T, {x : T | star (c.completedPairing hunit M x y) = c.completedPairing hunit M y x}
  have hclosed : IsClosed Q := isClosed_iInter fun y : T => isClosed_eq
      (continuous_star.comp ((c.completedPairing hunit M).continuous.clm_apply continuous_const))
      (c.completedPairing hunit M y).continuous
  have hmem : p ∈ Q := isClosed_property (c.dense_tensorInclusion hunit M) hclosed (fun x => by
    apply Set.mem_iInter.mpr
    intro z
    refine isClosed_property (c.dense_tensorInclusion hunit M)
      (isClosed_eq (continuous_star.comp (c.completedPairing hunit M (x : T)).continuous)
        ((c.completedPairing hunit M).continuous.clm_apply continuous_const)) (fun y => ?_) z
    change star (c.completedPairing hunit M (x : T) (y : T)) = c.completedPairing hunit M (y : T) (x : T)
    rw [c.completedPairing_coe, c.completedPairing_coe]
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    simp only [c.separatedPairing_mk, c.internalPairing_star]) p
  exact Set.mem_iInter.mp hmem q

theorem completedPairing_norm_le (p q : T) : ‖c.completedPairing hunit M p q‖ ≤ ‖p‖ * ‖q‖ := by
  have hb := (c.innerOnCLM hunit M).opNorm_extend_le (N := 1) (c.dense_tensorInclusion hunit M)
    (fun x => by simp [tensorInclusion, Completion.norm_coe])
  have hc : ‖c.completedPairing hunit M‖ ≤ 1 :=
    (by simpa only [completedPairing, NNReal.coe_one, one_mul] using hb : _ ≤ _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]
        exact c.norm_innerOn_le hunit M p)
  have hp := (c.completedPairing hunit M).le_of_opNorm_le hc p
  rw [one_mul] at hp
  exact ((c.completedPairing hunit M p).le_opNorm q).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg q))

end Bost.Analytic.KasparovCycle

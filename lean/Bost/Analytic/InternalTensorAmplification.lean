module

public import Bost.Analytic.InternalTensorCreation

@[expose] public section

noncomputable section
open OAI.LittleFinitistic
open UniformSpace Completion

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "X" => c.balancedTensor hunit M

def algebraicAmplification (T : M.adjointable) : X →ₗ[ℂ] X := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let f := (BalancedTensor.mk ℂ B M.V c.E.hilbert.V).comp T.val.toLinearMap
  exact BalancedTensor.lift f fun b x y => by
    change BalancedTensor.mk ℂ B M.V c.E.hilbert.V (T.val (M.right b x)) y =
      BalancedTensor.mk ℂ B M.V c.E.hilbert.V (T.val x) (c.representation b y)
    rw [(M.isAdjoint_star T).rightLinear]
    exact BalancedTensor.balance b (T.val x) y

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem algebraicAmplification_tmul (T : M.adjointable) (x : M.V) (y : c.E.hilbert.V) :
    c.algebraicAmplification hunit M T (c.internalTmul hunit M x y) =
      c.internalTmul hunit M (T.val x) y := rfl

def algebraicAmplificationHom : M.adjointable →ₐ[ℂ] Module.End ℂ X where
  toFun := c.algebraicAmplification hunit M
  map_one' := by
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    apply BalancedTensor.ext
    intro x y
    rfl
  map_zero' := by
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    apply BalancedTensor.ext
    intro x y
    change BalancedTensor.mk ℂ B M.V c.E.hilbert.V 0 y = 0
    rw [map_zero]
    rfl
  map_mul' T S := by
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    apply BalancedTensor.ext
    intro x y
    rfl
  map_add' T S := by
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    apply BalancedTensor.ext
    intro x y
    change BalancedTensor.mk ℂ B M.V c.E.hilbert.V (T.val x + S.val x) y =
      BalancedTensor.mk ℂ B M.V c.E.hilbert.V (T.val x) y +
        BalancedTensor.mk ℂ B M.V c.E.hilbert.V (S.val x) y
    rw [map_add]
    rfl
  commutes' r := by
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    apply BalancedTensor.ext
    intro x y
    change BalancedTensor.mk ℂ B M.V c.E.hilbert.V ((algebraMap ℂ (M.V →L[ℂ] M.V) r) x) y =
      r • BalancedTensor.mk ℂ B M.V c.E.hilbert.V x y
    rw [Algebra.algebraMap_eq_smul_one]
    change BalancedTensor.mk ℂ B M.V c.E.hilbert.V (r • x) y = _
    rw [map_smul]
    rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem algebraicAmplification_pairing (T : M.adjointable) (p q : X) :
    c.internalPairing hunit M (c.algebraicAmplification hunit M T p) q =
      c.internalPairing hunit M p (c.algebraicAmplification hunit M (star T) q) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp [internalPairing]
  | ht x y =>
    induction q using BalancedTensor.induction_on with
    | hz =>
      change c.internalPairing hunit M (c.algebraicAmplification hunit M T (c.internalTmul hunit M x y)) 0 =
        c.internalPairing hunit M (c.internalTmul hunit M x y) (c.algebraicAmplification hunit M (star T) 0)
      simp
    | ht z w =>
      change c.internalPairing hunit M (c.algebraicAmplification hunit M T (c.internalTmul hunit M x y))
        (c.internalTmul hunit M z w) = c.internalPairing hunit M (c.internalTmul hunit M x y)
        (c.algebraicAmplification hunit M (star T) (c.internalTmul hunit M z w))
      simp only [c.algebraicAmplification_tmul, c.internalPairing_tmul_left, c.internalPairingOn_tmul]
      rw [M.isAdjoint_star T x z]
    | ha a b ha hb =>
      rw [map_add, c.internalPairing_add_right, c.internalPairing_add_right, ha, hb]
  | ha a b ha hb =>
    rw [map_add, c.internalPairing_add_left, c.internalPairing_add_left, ha, hb]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private lemma amplification_square (T : M.adjointable) (p : X) :
    c.internalPairing hunit M p (c.algebraicAmplification hunit M (star T * T) p) =
      c.internalPairing hunit M (c.algebraicAmplification hunit M T p) (c.algebraicAmplification hunit M T p) := by
  rw [c.algebraicAmplification_pairing hunit M T]
  have h := DFunLike.congr_fun (map_mul (c.algebraicAmplificationHom hunit M) (star T) T) p
  exact congrArg (c.internalPairing hunit M p) h

theorem algebraicAmplification_square_nonneg (T : M.adjointable) (p : X) :
    0 ≤ c.internalPairing hunit M p (c.algebraicAmplification hunit M (star T * T) p) := by
  rw [c.amplification_square]
  exact c.internalPairing_nonneg hunit M _

local notation "S" => c.separatedTensor hunit M
local notation "Y" => c.completedTensor hunit M

private theorem norm_sep_sq (p : X) : ‖(Submodule.Quotient.mk p : S)‖ ^ 2 =
    ‖c.internalPairing hunit M p p‖ := by
  refine (CStarModule.norm_sq_eq (A := Cᵐᵒᵖ) (x := (Submodule.Quotient.mk p : S))).trans ?_
  change ‖c.separatedPairing hunit M (Submodule.Quotient.mk p) (Submodule.Quotient.mk p)‖ = _
  rw [c.separatedPairing_mk]

theorem algebraicAmplification_norm_le (T : M.adjointable) (p : X) :
    ‖(Submodule.Quotient.mk (c.algebraicAmplification hunit M T p) : S)‖ ≤
      ‖T‖ * ‖(Submodule.Quotient.mk p : S)‖ := by
  let : PartialOrder M.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M.adjointable := CStarAlgebra.spectralOrderedRing _
  let : ContinuousFunctionalCalculus ℝ M.adjointable IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
  let : NonnegSpectrumClass ℝ M.adjointable := CStarAlgebra.instNonnegSpectrumClass
  let d := ‖T‖ ^ 2
  let D := algebraMap ℝ M.adjointable d - star T * T
  have hD : 0 ≤ D := sub_nonneg.mpr ((CStarAlgebra.norm_le_iff_le_algebraMap (star T * T)
    (sq_nonneg ‖T‖) (star_mul_self_nonneg T)).mp (by rw [CStarRing.norm_star_mul_self, pow_two]))
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD
  have hp := c.algebraicAmplification_square_nonneg hunit M R p
  rw [← hR] at hp
  have hscalar : c.algebraicAmplification hunit M (algebraMap ℝ M.adjointable d) p = (d : ℂ) • p := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ M.adjointable]
    change c.algebraicAmplificationHom hunit M (algebraMap ℂ M.adjointable (d : ℂ)) p = _
    rw [AlgHom.commutes]
    rfl
  have hdiff : c.algebraicAmplification hunit M D p =
      (d : ℂ) • p - c.algebraicAmplification hunit M (star T * T) p := by
    change c.algebraicAmplificationHom hunit M (algebraMap ℝ M.adjointable d - star T * T) p = _
    rw [map_sub, LinearMap.sub_apply]
    exact congrArg (· - c.algebraicAmplification hunit M (star T * T) p) hscalar
  rw [hdiff, c.internalPairing_sub_right, c.internalPairing_smul_right, c.amplification_square] at hp
  have hsmul (z : C) : (d : ℂ) • z = d • z := (RCLike.real_smul_eq_coe_smul (K := ℂ) d z).symm
  rw [hsmul] at hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [c.norm_sep_sq, mul_pow, c.norm_sep_sq]
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_nonneg.mp hp)
    (c.internalPairing_nonneg hunit M _)).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])

def separatedAmplification (T : M.adjointable) : S →ₗ[ℂ] S :=
  (c.tensorRadical hunit M).mapQ (c.tensorRadical hunit M) (c.algebraicAmplification hunit M T) (fun p hp => by
    change c.algebraicAmplification hunit M T p ∈ c.tensorRadical hunit M
    have h := c.algebraicAmplification_norm_le hunit M T p
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hp, norm_zero, mul_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp (norm_le_zero_iff.mp h))

def separatedAmplificationCLM (T : M.adjointable) : S →L[ℂ] S :=
  (c.separatedAmplification hunit M T).mkContinuous ‖T‖ (fun p => by
    induction p using Submodule.Quotient.induction_on with | _ p =>
    exact c.algebraicAmplification_norm_le hunit M T p)

def completedAmplificationOn (T : M.adjointable) : Y →L[ℂ] Y :=
  ((c.tensorInclusion hunit M).comp (c.separatedAmplificationCLM hunit M T)).extend (c.tensorInclusion hunit M)

@[simp] theorem completedAmplificationOn_coe (T : M.adjointable) (p : X) :
    c.completedAmplificationOn hunit M T ((Submodule.Quotient.mk p : S) : Y) =
      ((Submodule.Quotient.mk (c.algebraicAmplification hunit M T p) : S) : Y) :=
  ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
    (c.isUniformInducing_tensorInclusion hunit M) (Submodule.Quotient.mk p)

theorem completedAmplificationOn_pairing (T : M.adjointable) (p q : Y) :
    c.completedPairing hunit M (c.completedAmplificationOn hunit M T p) q =
      c.completedPairing hunit M p (c.completedAmplificationOn hunit M (star T) q) := by
  let F := c.completedPairing hunit M
  induction p, q using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((F.continuous.comp ((c.completedAmplificationOn hunit M T).continuous.comp continuous_fst)).clm_apply continuous_snd)
      ((F.continuous.comp continuous_fst).clm_apply
        ((c.completedAmplificationOn hunit M (star T)).continuous.comp continuous_snd))
  | ih p q =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    induction q using Submodule.Quotient.induction_on with | _ q =>
    simp only [c.completedAmplificationOn_coe, c.completedPairing_coe,
      c.separatedPairing_mk, c.algebraicAmplification_pairing]

def completedAmplification (T : M.adjointable) : (c.internalTensorHilbertModule hunit M).adjointable :=
  ⟨c.completedAmplificationOn hunit M T, c.completedAmplificationOn hunit M (star T),
    c.completedAmplificationOn_pairing hunit M T⟩

theorem norm_completedAmplificationOn_le (T : M.adjointable) : ‖c.completedAmplificationOn hunit M T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro p
  induction p using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (c.completedAmplificationOn hunit M T).continuous)
      (continuous_const.mul continuous_norm)
  | ih p =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    rw [c.completedAmplificationOn_coe, Completion.norm_coe, Completion.norm_coe]
    exact c.algebraicAmplification_norm_le hunit M T p

@[simp] theorem completedAmplificationOn_creation (T : M.adjointable) (x : M.V) (y : c.E.hilbert.V) :
    c.completedAmplificationOn hunit M T (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M (T.val x) y := by
  rw [c.tensorCreation_tmul, c.completedAmplificationOn_coe, c.algebraicAmplification_tmul, c.tensorCreation_tmul]

theorem amplification_rankOne_of_unit (u : c.E.hilbert.V)
    (hu : ∀ v, c.E.hilbert.right (c.E.hilbert.inner u v) u = v) (x y : M.V) :
    c.completedAmplificationOn hunit M (M.adjointableRankOne x y) =
      (c.internalTensorHilbertModule hunit M).rankOne (c.tensorCreation hunit M x u) (c.tensorCreation hunit M y u) := by
  let N := c.internalTensorHilbertModule hunit M
  apply c.tensorOperator_ext hunit M
  intro z v
  rw [c.completedAmplificationOn_creation]
  change c.tensorCreation hunit M (M.rankOne x y z) v =
    N.right (c.completedPairing hunit M (c.tensorCreation hunit M y u) (c.tensorCreation hunit M z v))
      (c.tensorCreation hunit M x u)
  rw [M.rankOne_apply, c.tensorCreation_balance, c.tensorCreation_pairing, c.tensorCreationAdjoint_tmul,
    c.tensorCreation_right, hu]

def tensorDenseLinear : X →ₗ[ℂ] Y :=
  (c.tensorInclusion hunit M).toLinearMap.comp (c.tensorRadical hunit M).mkQ

theorem tensorContinuousLinearMap_ext {F R : Y →L[ℂ] Y}
    (h : ∀ p, F (c.tensorDenseLinear hunit M p) = R (c.tensorDenseLinear hunit M p)) : F = R := by
  apply ContinuousLinearMap.ext
  intro p
  induction p using Completion.induction_on with
  | hp => exact isClosed_eq F.continuous R.continuous
  | ih p =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    exact h p

def completedAmplificationHom : M.adjointable →⋆ₐ[ℂ] (c.internalTensorHilbertModule hunit M).adjointable where
  toFun := c.completedAmplification hunit M
  map_one' := by
    apply Subtype.ext
    apply c.tensorContinuousLinearMap_ext hunit M
    intro p
    change c.completedAmplificationOn hunit M 1 ((Submodule.Quotient.mk p : S) : Y) = _
    rw [c.completedAmplificationOn_coe]
    change c.tensorDenseLinear hunit M ((c.algebraicAmplificationHom hunit M 1) p) = _
    rw [map_one]
    rfl
  map_mul' T R := by
    apply Subtype.ext
    apply c.tensorContinuousLinearMap_ext hunit M
    intro p
    change c.completedAmplificationOn hunit M (T * R) ((Submodule.Quotient.mk p : S) : Y) =
      c.completedAmplificationOn hunit M T (c.completedAmplificationOn hunit M R ((Submodule.Quotient.mk p : S) : Y))
    simp only [c.completedAmplificationOn_coe]
    change c.tensorDenseLinear hunit M ((c.algebraicAmplificationHom hunit M (T * R)) p) = _
    rw [map_mul]
    rfl
  map_zero' := by
    apply Subtype.ext
    apply c.tensorContinuousLinearMap_ext hunit M
    intro p
    change c.completedAmplificationOn hunit M 0 ((Submodule.Quotient.mk p : S) : Y) = 0
    rw [c.completedAmplificationOn_coe]
    change c.tensorDenseLinear hunit M ((c.algebraicAmplificationHom hunit M 0) p) = 0
    rw [map_zero]
    exact map_zero (c.tensorDenseLinear hunit M)
  map_add' T R := by
    apply Subtype.ext
    apply c.tensorContinuousLinearMap_ext hunit M
    intro p
    change c.completedAmplificationOn hunit M (T + R) ((Submodule.Quotient.mk p : S) : Y) =
      c.completedAmplificationOn hunit M T ((Submodule.Quotient.mk p : S) : Y) +
        c.completedAmplificationOn hunit M R ((Submodule.Quotient.mk p : S) : Y)
    simp only [c.completedAmplificationOn_coe]
    let F := c.algebraicAmplificationHom hunit M
    have ha : F (T + R) p = F T p + F R p :=
      DFunLike.congr_fun (F.map_add T R) p
    exact (congrArg (c.tensorDenseLinear hunit M) ha).trans (map_add (c.tensorDenseLinear hunit M) _ _)
  commutes' r := by
    apply Subtype.ext
    apply c.tensorContinuousLinearMap_ext hunit M
    intro p
    change c.completedAmplificationOn hunit M (algebraMap ℂ M.adjointable r) ((Submodule.Quotient.mk p : S) : Y) =
      r • ((Submodule.Quotient.mk p : S) : Y)
    rw [c.completedAmplificationOn_coe]
    change c.tensorDenseLinear hunit M ((c.algebraicAmplificationHom hunit M (algebraMap ℂ M.adjointable r)) p) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact map_smul (c.tensorDenseLinear hunit M) r p
  map_star' T := by
    apply Subtype.ext
    exact (((c.internalTensorHilbertModule hunit M).isAdjoint_star (c.completedAmplification hunit M T)).unique
      (show (c.internalTensorHilbertModule hunit M).IsAdjoint (c.completedAmplification hunit M T).val
        (c.completedAmplification hunit M (star T)).val from c.completedAmplificationOn_pairing hunit M T)).symm

def completedAmplificationCLM : M.adjointable →L[ℂ] (Y →L[ℂ] Y) :=
  ({ toFun := c.completedAmplificationOn hunit M
     map_add' a b := congrArg Subtype.val ((c.completedAmplificationHom hunit M).map_add a b)
     map_smul' r a := by
       have h := (c.completedAmplificationHom hunit M).toAlgHom.toLinearMap.map_smul r a
       exact congrArg Subtype.val h } :
    M.adjointable →ₗ[ℂ] (Y →L[ℂ] Y)).mkContinuous 1 (fun a =>
      (c.norm_completedAmplificationOn_le hunit M a).trans_eq (one_mul _).symm)

@[simp] theorem completedAmplificationCLM_apply (R : M.adjointable) :
    c.completedAmplificationCLM hunit M R = c.completedAmplificationOn hunit M R := rfl

end Bost.Analytic.KasparovCycle

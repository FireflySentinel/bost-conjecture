module

public import Bost.Criterion.Haar.CompactGreenJulgCompressionOperators
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.KK.Group.Diagonal
public import Bost.KK.Descent.Factorization.Quasihom

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic KK.Group KK.Factorization Set

section ScalarProjection

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B}
  (c : KasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable

def scalarCycleProjection : D := KK.Uniqueness.repAdj c 1

local notation "P" => scalarCycleProjection c
theorem scalarCycleProjection_square : P*P=P := by
  apply Subtype.ext
  change c.representation (1:ℂ)*c.representation 1=c.representation 1
  rw [← map_mul,one_mul]

theorem scalarCycleProjection_star : star P=P := by
  unfold scalarCycleProjection
  rw [KK.Uniqueness.repAdj_star,star_one]

theorem scalarCycleRepresentation (a : ℂ) : c.representation a=a • (P).val := by
  have h : c.representation (a • (1:ℂ))=a • c.representation 1 := map_smul _ a 1
  change c.representation a = a • c.representation 1
  simpa only [smul_eq_mul,mul_one] using h

theorem scalarCycleProjection_grading : Commute c.grading P :=
  Subtype.ext (c.representation_even 1)

theorem scalarCycleProjection_equivariant (g : G) : c.E.translate g P=P :=
  Subtype.ext (c.representation_equivariant g 1)

end ScalarProjection

section ScalarRestriction

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B}
  (c : KasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => scalarCycleProjection c

variable (V : Submodule ℂ c.E.hilbert.V) (hV : IsClosed (V : Set c.E.hilbert.V))
  (hr : ∀ (b : B) (v : V), c.E.hilbert.right b v.val ∈ V)

local notation "N" => HilbertModule.closedModule M V hV hr

variable (he : (V : Set c.E.hilbert.V)=range (scalarCycleProjection c).val)
  (hF : Commute c.operator (scalarCycleProjection c))

abbrev scalarCycleRestrictedOperator : (N).adjointable :=
  (M).closedModuleRestrict V hV hr P (scalarCycleProjection_star c) he c.operator hF

abbrev scalarCycleRestrictedGrading : (N).adjointable :=
  (M).closedModuleRestrict V hV hr P (scalarCycleProjection_star c) he c.grading (scalarCycleProjection_grading c)

theorem scalarRestrictedOperator_square_compact :
    (scalarCycleRestrictedOperator c V hV hr he hF).val *
      (scalarCycleRestrictedOperator c V hV hr he hF).val -1 ∈ (N).compactOperators := by
  let T : D := c.operator*c.operator-1
  have hT : Commute T P := (hF.mul_left hF).sub_left (Commute.one_left _)
  have hK : (T*P).val ∈ (M).compactOperators := c.compact_square 1
  have h := (M).closedModuleRestrict_compact V hV hr P (scalarCycleProjection_square c)
    (scalarCycleProjection_star c) he T hT hK
  exact h

theorem scalarRestrictedOperator_adjoint_compact :
    (scalarCycleRestrictedOperator c V hV hr he hF).val -
      (star (scalarCycleRestrictedOperator c V hV hr he hF)).val ∈ (N).compactOperators := by
  let T : D := c.operator-star c.operator
  have hT : Commute T P := hF.sub_left ((M).closedModule_star_commute P (scalarCycleProjection_star c) c.operator hF)
  have hK : (T*P).val ∈ (M).compactOperators := c.compact_adjoint 1
  have h := (M).closedModuleRestrict_compact V hV hr P (scalarCycleProjection_square c)
    (scalarCycleProjection_star c) he T hT hK
  have heq : ((M).closedModuleRestrict V hV hr P (scalarCycleProjection_star c) he T hT).val =
    (scalarCycleRestrictedOperator c V hV hr he hF).val -
      (star (scalarCycleRestrictedOperator c V hV hr he hF)).val := by
    rw [(M).closedModuleRestrict_star]
    rfl
  exact heq ▸ h

end ScalarRestriction

variable {B : Type*} [NonUnitalCStarAlgebra B]
  (c : KasparovCycle (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ℂ)
    (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} B))

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => scalarCycleProjection c

variable (V : Submodule ℂ c.E.hilbert.V) (hV : IsClosed (V : Set c.E.hilbert.V))
  (hr : ∀ (b : B) (v : V), c.E.hilbert.right b v.val ∈ V)

local notation "N" => HilbertModule.closedModule M V hV hr

variable (he : (V : Set c.E.hilbert.V)=range (scalarCycleProjection c).val)
  (hF : Commute c.operator (scalarCycleProjection c))

abbrev scalarCompressedEquivariant : EquivariantHilbertModule (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} B) where
  hilbert := N
  act _ := LinearIsometryEquiv.refl ℂ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := rfl
  act_inner _ _ _ := rfl

def scalarRestrictedCycle : KasparovCycle (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ℂ)
    (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} B) where
  E := scalarCompressedEquivariant c V hV hr
  countablyGenerated := (M).closedModuleProject_countablyGenerated V hV hr P (scalarCycleProjection_square c) he c.countablyGenerated
  grading := scalarCycleRestrictedGrading c V hV hr he
  grading_star := by
    rw [(M).closedModuleRestrict_star]
    exact Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun T : D => T.val x.val) c.grading_star))
  grading_square := by
    apply Subtype.ext
    ext x
    apply Subtype.ext
    exact congrArg (fun T : D => T.val x.val) c.grading_square
  grading_equivariant _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  representation :=
    { toFun := fun a => a • 1
      map_zero' := zero_smul _ _
      map_add' _ _ := add_smul _ _ _
      map_mul' a b := by rw [smul_mul_smul_comm,mul_one]
      map_smul' a b := by rw [smul_smul]; rfl }
  representation_star a := by
    intro x y
    change (N).inner (a • x) y=(N).inner x (star a • y)
    rw [(N).inner_smul_left,(N).inner_smul]
  representation_bound a := by
    change ‖a • (1 : (N).V →L[ℂ] (N).V)‖≤‖a‖
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le
  representation_even a := by
    change _ * (a • (1 : (N).V →L[ℂ] (N).V))=(a • (1 : (N).V →L[ℂ] (N).V))*_
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  representation_equivariant _ _ := ContinuousLinearMap.ext fun _ => rfl
  operator := scalarCycleRestrictedOperator c V hV hr he hF
  operator_odd := by
    apply Subtype.ext
    ext x
    apply Subtype.ext
    exact congrArg (fun T : D => T.val x.val) c.operator_odd
  compact_commutator a := by
    change _ * (a • 1) - (a • 1) * _ ∈ (N).compactOperators
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
    exact (N).compactOperators.zero_mem
  compact_square a := by
    change ((_ : (N).V →L[ℂ] (N).V)*_ -1) * (a • 1) ∈ (N).compactOperators
    rw [mul_smul_comm,mul_one]
    exact (N).compactOperators.smul_mem a (scalarRestrictedOperator_square_compact c V hV hr he hF)
  compact_adjoint a := by
    change ((_ : (N).V →L[ℂ] (N).V)-_) * (a • 1) ∈ (N).compactOperators
    rw [mul_smul_comm,mul_one]
    exact (N).compactOperators.smul_mem a (scalarRestrictedOperator_adjoint_compact c V hV hr he hF)
  compact_equivariance g a := by
    have h : (scalarCompressedEquivariant c V hV hr).translateMap g
      (scalarCycleRestrictedOperator c V hV hr he hF).val=(scalarCycleRestrictedOperator c V hV hr he hF).val :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [h,sub_self,zero_mul]
    exact (N).compactOperators.zero_mem

end Bost.Criterion.Haar

module

public import Bost.Almost.InducedOperators

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
    (c : ContinuousKasparovCycle α β)

local instance : StarModule ℂ (Induced K β) := inferInstance

def fibreRepresentation : A →L[ℂ] (c.E.hilbert.V →L[ℂ] c.E.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := c.representation
      map_add' := map_add c.representation
      map_smul' := map_smul c.representation }
    1 (fun a => by rw [one_mul]; exact c.representation_bound a)

omit [IsTopologicalGroup G] [α.PreservesStar] [β.PreservesStar] in
@[simp] theorem fibreRepresentation_apply (a : A) : fibreRepresentation K c a = c.representation a := rfl

def inducedRepresentationField (a : Induced K α) : InducedOperatorField K c.E where
  operator g := c.representation ((a : G →ᵇ A) g)
  continuous_apply := ((fibreRepresentation K c).continuous.comp ((a : G →ᵇ A).continuous.comp continuous_fst)).clm_apply continuous_snd
  normBound := ‖a‖
  normBound_nonneg := norm_nonneg _
  norm_le g := (c.representation_bound _).trans (a.norm_apply_le g)
  covariance g k x := by
    change c.representation ((a:G →ᵇ A) (g*k)) (c.E.act k⁻¹ x) =
      c.E.act k⁻¹ (c.representation ((a:G →ᵇ A) g) x)
    rw [a.apply_mul,← c.representation_equivariant,c.E.translateMap_apply,inv_inv,c.E.act_inv]

local instance inducedRepresentationSectionsMulAction : MulAction ℂ (InducedSections K c.E) :=
  (Submodule.module (inducedSections K c.E)).toMulAction

local instance inducedRepresentationSectionsAction : DistribMulAction ℂ (InducedSections K c.E) :=
  (Submodule.module (inducedSections K c.E)).toDistribMulAction

local notation "RepOp" => (InducedSections K c.E →L[ℂ] InducedSections K c.E)

local instance inducedRepresentationOperatorAction : DistribMulAction ℂ RepOp :=
  ContinuousLinearMap.distribMulAction

def inducedRepresentation : Induced K α →ₙₐ[ℂ] RepOp where
  toFun a := (inducedRepresentationField K c a).toCLM
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by
    change c.representation 0 (x.val g) = 0
    rw [map_zero,zero_apply])
  map_add' a b := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by
    change c.representation (((a:G →ᵇ A) g)+((b:G →ᵇ A) g)) (x.val g) = _
    rw [map_add,add_apply]
    rfl)
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by
    change c.representation (((a:G →ᵇ A) g)*((b:G →ᵇ A) g)) (x.val g) = _
    rw [map_mul]
    rfl)
  map_smul' z a := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by
    change c.representation (z • ((a:G →ᵇ A) g)) (x.val g) = _
    rw [map_smul,smul_apply]
    rfl)

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem inducedRepresentation_apply (a : Induced K α) (x : InducedSections K c.E) (g : G) :
    (inducedRepresentation K c a x).val g = c.representation ((a:G →ᵇ A) g) (x.val g) := rfl

omit [IsTopologicalGroup G] [β.PreservesStar] in
theorem inducedRepresentation_norm (a : Induced K α) : ‖inducedRepresentation K c a‖ ≤ ‖a‖ :=
  (inducedRepresentationField K c a).toCLM_norm_le

omit [IsTopologicalGroup G] in
theorem inducedRepresentation_adjoint (a : Induced K α) :
    (inducedHilbertModule K c.E).IsAdjoint (inducedRepresentation K c a) (inducedRepresentation K c (star a)) :=
  (inducedRepresentationField K c a).toCLM_isAdjoint (inducedRepresentationField K c (star a))
    (fun g => c.representation_star ((a:G →ᵇ A) g))

theorem inducedRepresentation_covariance (a : Induced K α) (g : G) :
    (inducedEquivariantModule K c.E).translateMap g (inducedRepresentation K c a) =
      inducedRepresentation K c (inducedAction K α g a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro y
  change (((inducedEquivariantModule K c.E).translateMap g (inducedRepresentation K c a)) x).val y = _
  rw [(inducedEquivariantModule K c.E).translateMap_apply,inducedEquivariantModule_act_apply,inducedRepresentation_apply,inducedEquivariantModule_act_apply,inducedRepresentation_apply,inducedAction_apply,inv_inv,mul_inv_cancel_left]

def inducedGradingField : InducedOperatorField K c.E where
  operator _ := c.grading.val
  continuous_apply := c.grading.val.continuous.comp continuous_snd
  normBound := ‖c.grading.val‖
  normBound_nonneg := norm_nonneg _
  norm_le _ := le_rfl
  covariance g k x := by
    have hh' := congrArg (fun F : c.E.hilbert.adjointable => F.val (c.E.act k⁻¹ x)) (c.grading_equivariant k⁻¹)
    rw [c.E.translate_val,c.E.translateMap_apply,inv_inv] at hh'
    rw [c.E.act_inv] at hh'
    exact hh'.symm

def inducedGrading : (inducedHilbertModule K c.E).adjointable :=
  (inducedGradingField K c).toAdjointable (inducedGradingField K c)
    (fun _ => by change c.E.hilbert.IsAdjoint c.grading.val c.grading.val; simpa only [c.grading_star] using c.E.hilbert.isAdjoint_star c.grading)

omit [IsTopologicalGroup G] [α.PreservesStar] in
@[simp] theorem inducedGrading_apply (x : InducedSections K c.E) (g : G) :
    ((inducedGrading K c).val x).val g = c.grading.val (x.val g) := rfl

omit [IsTopologicalGroup G] [α.PreservesStar] in
theorem inducedGrading_adjointVal : (inducedHilbertModule K c.E).adjointVal (inducedGrading K c) = (inducedGrading K c).val := by
  exact ((inducedHilbertModule K c.E).isAdjoint_adjointVal (inducedGrading K c)).unique
    ((inducedGradingField K c).toCLM_isAdjoint (inducedGradingField K c)
      (fun _ => by change c.E.hilbert.IsAdjoint c.grading.val c.grading.val; simpa only [c.grading_star] using c.E.hilbert.isAdjoint_star c.grading))

omit [IsTopologicalGroup G] [α.PreservesStar] in
theorem inducedGrading_square : inducedGrading K c * inducedGrading K c = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  change c.grading.val (c.grading.val (x.val g)) = x.val g
  exact congrArg (fun S : c.E.hilbert.adjointable => S.val (x.val g)) c.grading_square

omit [α.PreservesStar] in
theorem inducedGrading_equivariant (g : G) : (inducedEquivariantModule K c.E).translate g (inducedGrading K c) = inducedGrading K c := by
  apply Subtype.ext
  rw [(inducedEquivariantModule K c.E).translate_val]
  apply ContinuousLinearMap.ext
  intro x
  rw [(inducedEquivariantModule K c.E).translateMap_apply]
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro y
  rw [inducedEquivariantModule_act_apply,inducedGrading_apply,inducedEquivariantModule_act_apply,inducedGrading_apply,inv_inv,mul_inv_cancel_left]

omit [IsTopologicalGroup G] in
theorem inducedRepresentation_even (a : Induced K α) :
    (inducedGrading K c).val * inducedRepresentation K c a = inducedRepresentation K c a * (inducedGrading K c).val := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  exact congrArg (fun T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => T (x.val g)) (c.representation_even ((a:G →ᵇ A) g))

end Bost.Lafforgue.Dirac

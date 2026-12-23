module

public import Bost.LocallyCompact.KasparovUnitization
public import Bost.LocallyCompact.KasparovDirectSum

@[expose] public section

noncomputable section
open ContinuousLinearMap TopologicalSpace
open scoped CStarAlgebra

set_option backward.isDefEq.respectTransparency false

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [α.PreservesStar]
    (c : KasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => HilbertModule.directSumEquivariant c.E c.E
local notation "W" => EquivariantHilbertModule.hilbert (D)
local notation "C" => c.E.hilbert.directSumCoordinates c.E.hilbert
abbrev unitalCarrierDiagonal :
    ((M).adjointable × (M).adjointable) →⋆ₐ[ℂ] (W).adjointable :=
  c.E.hilbert.diagonalAdjointable c.E.hilbert
abbrev unitalCarrierSwap : (W).adjointable := c.E.hilbert.swapAdjointable
local notation "δ" => c.unitalCarrierDiagonal
local notation "Γ" => (δ) (c.grading,-c.grading)
local notation "S" => c.unitalCarrierSwap

def tensorCarrierRepresentation : Unitization ℂ A →⋆ₐ[ℂ] (W).adjointable :=
  let d : (M).adjointable →⋆ₐ[ℂ] (M).adjointable × (M).adjointable :=
    { toFun := fun a => (a,a), map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun _ _ => rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }
  ((δ).comp d).comp c.cstarUnitizedRepresentation

local notation "π" => tensorCarrierRepresentation c

omit [TopologicalSpace G] [α.PreservesStar] in
private theorem tensorCarrierRep_apply (a : Unitization ℂ A) (x : (W).V) :
    ((π) a).val x = (C).symm ((c.cstarUnitizedRepresentation a).val (C x).1,
      (c.cstarUnitizedRepresentation a).val (C x).2) := rfl

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_countablyGenerated [SeparableSpace B] : (W).CountablyGenerated := by
  letI : SeparableSpace (M).V := (M).separableSpace_of_countablyGenerated c.countablyGenerated
  letI : SeparableSpace (W).V := (C).symm.surjective.denseRange.separableSpace
    ((M).continuous_directSumCoordinates_symm (M))
  exact (W).countablyGenerated_of_separableSpace

theorem tensorCarrier_translate_rep (g : G) (a : Unitization ℂ A) :
    (D).translateMap g ((π) a).val = ((π) (α.cstarUnitization g a)).val := by
  let F : (((M).V →L[ℂ] (M).V) × ((M).V →L[ℂ] (M).V)) →ₐ[ℂ] ((W).V →L[ℂ] (W).V) :=
    (M).diagonalOperatorAlgHom (M)
  let T := (c.cstarUnitizedRepresentation a).val
  change (D).translateMap g (F (T,T)) = _
  rw [c.E.translateMap_diagonalOperator c.E]
  have h := congrArg Subtype.val (c.cstarUnitizedRepresentation_equivariant g a)
  exact congrArg (fun d => F (d,d)) h

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_translate_grading (g : G) : (D).translate g (Γ) = (Γ) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  change (c.E.act g (c.grading.val (c.E.act g⁻¹ (C x).1)),
    c.E.act g (-(c.grading.val (c.E.act g⁻¹ (C x).2)))) =
      (c.grading.val (C x).1,-c.grading.val (C x).2)
  have h (y : (M).V) : c.E.act g (c.grading.val (c.E.act g⁻¹ y))=c.grading.val y :=
    congrArg (fun R : (M).adjointable => R.val y) (c.grading_equivariant g)
  rw [map_neg,h,h]

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_translate_swap (g : G) : (D).translateMap g (S).val = (S).val := by
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  change (c.E.act g (c.E.act g⁻¹ (C x).2),c.E.act g (c.E.act g⁻¹ (C x).1)) = ((C x).2,(C x).1)
  rw [c.E.act_inv,c.E.act_inv]

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_grading_star : star (Γ) = (Γ) := by
  rw [← map_star]
  exact congrArg (δ) (Prod.ext c.grading_star (show star (-c.grading) = -c.grading by rw [star_neg,c.grading_star]))

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_grading_square : (Γ)*(Γ) = 1 := by
  rw [← map_mul,← (δ).map_one]
  exact congrArg (δ) (Prod.ext c.grading_square (by simp [c.grading_square]))

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_operator_odd : (Γ)*(S) = -((S)*(Γ)) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  change (c.grading.val (C x).2,-c.grading.val (C x).1) =
    (-(-c.grading.val (C x).2),-c.grading.val (C x).1)
  rw [neg_neg]

omit [TopologicalSpace G] [α.PreservesStar] in
theorem tensorCarrier_operator_comm (a : Unitization ℂ A) :
    (S).val*((π) a).val = ((π) a).val*(S).val := by
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  rfl

def unitalTensorCarrier [SeparableSpace B] : KasparovCycle α.cstarUnitization β where
  E := (D)
  countablyGenerated := c.tensorCarrier_countablyGenerated
  grading := (Γ)
  grading_star := c.tensorCarrier_grading_star
  grading_square := c.tensorCarrier_grading_square
  grading_equivariant := c.tensorCarrier_translate_grading
  representation := (W).adjointable.val.toNonUnitalAlgHom.comp (π).toAlgHom.toNonUnitalAlgHom
  representation_star a := by
    change (W).IsAdjoint ((π) a).val ((π) (star a)).val
    rw [map_star]
    exact (W).isAdjoint_star ((π) a)
  representation_bound a := NonUnitalStarAlgHom.norm_apply_le (π) a
  representation_even a := by
    apply ContinuousLinearMap.ext
    intro x
    apply (C).injective
    let T := (c.cstarUnitizedRepresentation a).val
    have h : c.grading.val*T=T*c.grading.val := by
      change c.grading.val*(c.cstarUnitizedRepresentation a).val =
        (c.cstarUnitizedRepresentation a).val*c.grading.val
      rw [c.cstarUnitizedRepresentation_apply,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        mul_one,one_mul,c.representation_even]
    have he (y : (M).V) : c.grading.val (T y)=T (c.grading.val y) :=
      congrArg (fun V : (M).V →L[ℂ] (M).V => V y) h
    change (c.grading.val (T (C x).1),-c.grading.val (T (C x).2)) =
      (T (c.grading.val (C x).1),T (-(c.grading.val (C x).2)))
    rw [he,he,map_neg]
  representation_equivariant := c.tensorCarrier_translate_rep
  operator := (S)
  operator_odd := c.tensorCarrier_operator_odd
  compact_commutator a := by
    change (S).val*((π) a).val - ((π) a).val*(S).val ∈ (W).compactOperators
    rw [c.tensorCarrier_operator_comm,sub_self]
    exact (W).compactOperators.zero_mem
  compact_square a := by
    change (((S)*(S)).val-1)*((π) a).val ∈ (W).compactOperators
    rw [(M).swapAdjointable_square]
    change (1-1)*((π) a).val ∈ (W).compactOperators
    rw [sub_self,zero_mul]
    exact (W).compactOperators.zero_mem
  compact_adjoint a := by
    change ((S).val-(star (S)).val)*((π) a).val ∈ (W).compactOperators
    rw [(M).swapAdjointable_star,sub_self,zero_mul]
    exact (W).compactOperators.zero_mem
  compact_equivariance g a := by
    change ((D).translateMap g (S).val-(S).val)*((π) a).val ∈ (W).compactOperators
    rw [c.tensorCarrier_translate_swap,sub_self,zero_mul]
    exact (W).compactOperators.zero_mem

theorem unitalTensorCarrier_representation_one [SeparableSpace B] : (c.unitalTensorCarrier).representation 1 = 1 :=
  ((W).adjointable.val.comp (π).toAlgHom).map_one

theorem unitalTensorCarrier_degenerate [SeparableSpace B] : (c.unitalTensorCarrier).Degenerate := by
  refine ⟨c.tensorCarrier_operator_comm,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · change (((S)*(S)).val-1)*((π) a).val = 0
    rw [(M).swapAdjointable_square]
    change (1-1)*((π) a).val = 0
    rw [sub_self,zero_mul]
  · change ((S).val-(star (S)).val)*((π) a).val = 0
    rw [(M).swapAdjointable_star,sub_self,zero_mul]
  · change ((D).translateMap g (S).val-(S).val)*((π) a).val = 0
    rw [c.tensorCarrier_translate_swap,sub_self,zero_mul]

end Bost.Analytic.KasparovCycle

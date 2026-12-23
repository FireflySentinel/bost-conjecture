module

public import Bost.Analytic.InternalTensorGrading
public import Bost.LocallyCompact.InternalTensorContinuity
public import Bost.LocallyCompact.KasparovUnitization

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1 = 1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "J" => c.tensorCreation hunit (M)
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading


def internalTensorRepresentation : A →⋆ₙₐ[ℂ] (T).adjointable :=
  (c.completedAmplificationHom hunit (M)).toNonUnitalStarAlgHom.comp d.adjointableRepresentation

local notation "π" => c.internalTensorRepresentation hunit d

omit [TopologicalSpace G] in
theorem internalTensorRepresentation_creation (a : A) (x : (M).V) (y : c.E.hilbert.V) :
    ((π) a).val ((J) x y) = (J) (d.representation a x) y :=
  c.completedAmplificationOn_creation hunit (M) (d.adjointableRepresentation a) x y

omit [TopologicalSpace G] in
theorem internalTensorRepresentation_equivariant (g : G) (a : A) :
    (ET).translate g ((π) a) = (π) (α g a) := by
  let amp := c.completedAmplificationHom hunit (M)
  have h : d.E.translate g (d.adjointableRepresentation a) = d.adjointableRepresentation (α g a) :=
    Subtype.ext (d.representation_equivariant g a)
  change (ET).translate g (amp (d.adjointableRepresentation a)) = amp (d.adjointableRepresentation (α g a))
  exact (c.completedAmplification_translate_adjointable hunit d.E g _).trans (congrArg amp h)

theorem internalTensorRepresentation_even (a : A) : Commute (Γ) ((π) a) := by
  apply Subtype.ext
  apply c.tensorOperator_ext hunit (M)
  intro x y
  let R : (T).V →L[ℂ] (T).V := ((π) a).val
  let D : (T).V →L[ℂ] (T).V := (Γ).val
  change D (R ((J) x y)) = R (D ((J) x y))
  have hR (z : (M).V) (w : c.E.hilbert.V) : R ((J) z w) = (J) (d.representation a z) w :=
    c.internalTensorRepresentation_creation hunit d a z w
  have hD (z : (M).V) (w : c.E.hilbert.V) : D ((J) z w) = (J) (d.grading.val z) (c.grading.val w) :=
    c.internalTensorGrading_creation hunit (M) d.grading z w
  rw [hR,hD,hD,hR]
  exact congrArg (fun z : (M).V => (J) z (c.grading.val y))
    (congrArg (fun L : (M).V →L[ℂ] (M).V => L x) (d.representation_even a))

omit [TopologicalSpace G] in
theorem internalTensorGrading_equivariant (g : G) : (ET).translate g (Γ) = (Γ) := by
  apply Subtype.ext
  apply c.tensorOperator_ext hunit (M)
  intro x y
  let D : (T).V →L[ℂ] (T).V := (Γ).val
  let U (h : G) : (T).V → (T).V := (ET).act h
  change U g (D (U g⁻¹ ((J) x y))) = D ((J) x y)
  have hU (h : G) (z : (M).V) (w : c.E.hilbert.V) :
      U h ((J) z w) = (J) (d.E.act h z) (c.E.act h w) :=
    c.completedTensorAction_creation hunit d.E h z w
  have hD (z : (M).V) (w : c.E.hilbert.V) :
      D ((J) z w) = (J) (d.grading.val z) (c.grading.val w) :=
    c.internalTensorGrading_creation hunit (M) d.grading z w
  rw [hU,hD,hU,hD]
  exact congrArg₂ (fun z w => (J) z w)
    (congrArg (fun R : (M).adjointable => R.val x) (d.grading_equivariant g))
    (congrArg (fun R : c.E.hilbert.adjointable => R.val y) (c.grading_equivariant g))

omit [TopologicalSpace G] in
theorem internalTensorFirstOperator_odd :
    let P := c.completedAmplificationHom hunit (M) d.operator
    (Γ)*P=-(P*(Γ)) := by
  let amp := c.completedAmplificationHom hunit (M)
  let A := amp d.grading
  let P := amp d.operator
  let D := c.secondTensorGrading hunit (M)
  have hAP : A*P=-(P*A) := by
    unfold A P
    rw [← map_mul,d.operator_odd,map_neg,map_mul]
  have hDP : D*P=P*D := (c.tensorGrading_factors_commute hunit (M) d.operator).eq.symm
  change (A*D)*P=-(P*(A*D))
  rw [mul_assoc,hDP,← mul_assoc,hAP,neg_mul,mul_assoc]

def cycleOnInternalTensor (F : (T).adjointable) (hF : IsSelfAdjoint F)
    (hOdd : (Γ)*F = -(F*(Γ)))
    (hComm : ∀ a, (F*((π) a)-((π) a)*F).val ∈ (T).compactOperators)
    (hSquare : ∀ a, ((F*F-1)*((π) a)).val ∈ (T).compactOperators)
    (hEquiv : ∀ g a, (((show (T).adjointable from (ET).translate g F)-F)*((π) a)).val ∈ (T).compactOperators) :
    KasparovCycle α γ where
  E := (ET)
  countablyGenerated := c.tensorCountablyGenerated hunit (M) d.countablyGenerated
  grading := (Γ)
  grading_star := c.internalTensorGrading_star hunit (M) d.grading d.grading_star
  grading_square := c.internalTensorGrading_square hunit (M) d.grading d.grading_square
  grading_equivariant := c.internalTensorGrading_equivariant hunit d
  representation := (T).adjointable.val.toNonUnitalAlgHom.comp (π).toNonUnitalAlgHom
  representation_star a := by
    change (T).IsAdjoint ((π) a).val ((π) (star a)).val
    rw [map_star]
    exact (T).isAdjoint_star ((π) a)
  representation_bound := NonUnitalStarAlgHom.norm_apply_le (π)
  representation_even a := congrArg Subtype.val (c.internalTensorRepresentation_even hunit d a).eq
  representation_equivariant g a := congrArg Subtype.val (c.internalTensorRepresentation_equivariant hunit d g a)
  operator := F
  operator_odd := hOdd
  compact_commutator := hComm
  compact_square := hSquare
  compact_adjoint a := by
    change ((F-star F)*((π) a)).val ∈ (T).compactOperators
    rw [hF.star_eq,sub_self,zero_mul]
    exact (T).compactOperators.zero_mem
  compact_equivariance := hEquiv

end Bost.Analytic.KasparovCycle

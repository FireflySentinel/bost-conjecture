module

public import Bost.Analytic.KasparovPathCompact
public import Bost.Analytic.KasparovPathAction
public import Bost.Analytic.KasparovOperatorHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)
  [StarOrderedRing C(I, B)]

local instance : StarModule ℂ C(I, B) := NonUnitalCStarAlgebra.toStarModule

local notation "V" => c.E.hilbert.V
local notation "U" => C(I, c.E.hilbert.V)
local notation "W" => c.E.hilbert.sectionHilbertModule (J := unitInterval)

def sectionRepresentation : A →ₙₐ[ℂ] (U →L[ℂ] U) where
  toFun a := c.E.hilbert.sectionOperator (ContinuousMap.const I (c.representation a))
  map_zero' := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => by
    change c.representation 0 (x t) = 0
    rw [map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_add c.representation a b) (x t)
  map_mul' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_mul c.representation a b) (x t)
  map_smul' r a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_smul c.representation r a) (x t)

omit [CStarRing A] [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
@[simp] private theorem sectionRepresentation_apply (a : A) (x : U) (t : I) :
    c.sectionRepresentation a x t = c.representation a (x t) := rfl

omit [CStarRing A] [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
theorem sectionRepresentation_bound (a : A) : ‖c.sectionRepresentation a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro x
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t => ?_
  exact ((c.representation a).le_of_opNorm_le (c.representation_bound a) (x t)).trans
    (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg a))

omit [CStarRing A] in
theorem sectionAdjointStar (F : C(I, c.E.hilbert.adjointable)) :
    (c.E.hilbert.sectionHilbertModule (J := I)).adjointVal (c.E.hilbert.sectionAdjointable F) =
      (c.E.hilbert.sectionAdjointable (star F)).val := by
  apply ((c.E.hilbert.sectionHilbertModule (J := I)).isAdjoint_adjointVal _).unique
  intro x y
  apply ContinuousMap.ext
  intro t
  exact c.E.hilbert.isAdjoint_star (F t) (x t) (y t)

def pathOperator {F H : c.Operator} (P : Path F H) : C(I, c.E.hilbert.adjointable) :=
  ⟨fun t => (P t).val, continuous_subtype_val.comp P.continuous⟩

def pathOperatorRaw {F H : c.Operator} (P : Path F H) : C(I, V →L[ℂ] V) :=
  ⟨fun t => (c.pathOperator P t).val, continuous_subtype_val.comp (c.pathOperator P).continuous⟩

def pathAdjointRaw {F H : c.Operator} (P : Path F H) : C(I, V →L[ℂ] V) :=
  ⟨fun t => (star (c.pathOperator P t)).val,
    continuous_subtype_val.comp (continuous_star.comp (c.pathOperator P).continuous)⟩

omit [CStarRing A] in
theorem pathOperatorCompactEquivariance {F H : c.Operator} (P : Path F H) (g : G) (a : A) :
    ((c.E.sectionEquivariantModule (J := I)).translateMap g
      (c.E.hilbert.sectionAdjointable (c.pathOperator P)).val -
      (c.E.hilbert.sectionAdjointable (c.pathOperator P)).val) * c.sectionRepresentation a ∈
        (W).compactOperators := by
  let : NormedAddCommGroup V := c.E.hilbert.normedGroup
  let : NormedSpace ℂ V := c.E.hilbert.normedSpace
  let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
  let : ContinuousSub (V →L[ℂ] V) := IsTopologicalAddGroup.to_continuousSub
  let : Ring C(I, V →L[ℂ] V) := ContinuousMap.instRing
  let R : C(I, V →L[ℂ] V) := ContinuousMap.const I (c.representation a)
  let Q := c.pathOperatorRaw P
  let Qg : C(I, V →L[ℂ] V) := ⟨fun t => c.E.translateMap g (Q t), (c.E.translateMap g).continuous.comp Q.continuous⟩
  let F : C(I, V →L[ℂ] V) := (Qg - Q) * R
  have h := c.E.hilbert.sectionOperator_mem_compact F (fun t => (P t).property.2.2.2.2 g a)
  have he : (c.E.sectionEquivariantModule (J := I)).translateMap g (c.E.hilbert.sectionAdjointable (c.pathOperator P)).val =
      c.E.hilbert.sectionOperator Qg := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
  have hg : ((c.E.sectionEquivariantModule (J := I)).translateMap g
      (c.E.hilbert.sectionAdjointable (c.pathOperator P)).val -
      c.E.hilbert.sectionOperator Q) * c.E.hilbert.sectionOperator R =
      (c.E.hilbert.sectionOperator Qg - c.E.hilbert.sectionOperator Q) *
        c.E.hilbert.sectionOperator R :=
    congrArg (fun T => (T - c.E.hilbert.sectionOperator Q) * c.E.hilbert.sectionOperator R) he
  change ((c.E.sectionEquivariantModule (J := I)).translateMap g
      (c.E.hilbert.sectionAdjointable (c.pathOperator P)).val -
      c.E.hilbert.sectionOperator Q) * c.E.hilbert.sectionOperator R ∈ _
  rw [hg]
  change (c.E.hilbert.sectionOperator Qg - c.E.hilbert.sectionOperator Q) *
    c.E.hilbert.sectionOperator R ∈ _
  simpa only [F, c.E.hilbert.sectionOperator_mul, c.E.hilbert.sectionOperator_sub] using h

def realizeOperatorHomotopy {F H : c.Operator} (P : Path F H) :
    KasparovCycle α (sectionAction (J := I) β) where
  E := c.E.sectionEquivariantModule (J := I)
  countablyGenerated := c.E.hilbert.section_countablyGenerated c.countablyGenerated
  grading := c.E.hilbert.sectionAdjointable (ContinuousMap.const I c.grading)
  grading_star := by
    apply Subtype.ext
    change (c.E.hilbert.sectionHilbertModule (J := I)).adjointVal
      (c.E.hilbert.sectionAdjointable (ContinuousMap.const I c.grading)) = _
    rw [c.sectionAdjointStar]
    exact congrArg (fun F => (c.E.hilbert.sectionAdjointable F).val)
      (ContinuousMap.ext fun _ => c.grading_star)
  grading_square := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    exact DFunLike.congr_fun (congrArg Subtype.val c.grading_square) (x t)
  grading_equivariant g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    exact DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) (x t)
  representation := c.sectionRepresentation
  representation_star a := by
    intro x y
    apply ContinuousMap.ext
    intro t
    exact c.representation_star a (x t) (y t)
  representation_bound := c.sectionRepresentation_bound
  representation_even a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_even a) (x t)
  representation_equivariant g a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_equivariant g a) (x t)
  operator := c.E.hilbert.sectionAdjointable (c.pathOperator P)
  operator_odd := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    exact DFunLike.congr_fun (congrArg Subtype.val (P t).property.1) (x t)
  compact_commutator a := by
    let : NormedAddCommGroup V := c.E.hilbert.normedGroup
    let : NormedSpace ℂ V := c.E.hilbert.normedSpace
    let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
    let : ContinuousSub (V →L[ℂ] V) := IsTopologicalAddGroup.to_continuousSub
    let : Ring C(I, V →L[ℂ] V) := ContinuousMap.instRing
    let R : C(I, V →L[ℂ] V) := ContinuousMap.const I (c.representation a)
    let Q := c.pathOperatorRaw P
    let F : C(I, V →L[ℂ] V) := Q * R - R * Q
    have h := c.E.hilbert.sectionOperator_mem_compact F (fun t => (P t).property.2.1 a)
    change c.E.hilbert.sectionOperator Q * c.E.hilbert.sectionOperator R -
      c.E.hilbert.sectionOperator R * c.E.hilbert.sectionOperator Q ∈ _
    simpa only [F, c.E.hilbert.sectionOperator_sub, c.E.hilbert.sectionOperator_mul] using h
  compact_square a := by
    let : NormedAddCommGroup V := c.E.hilbert.normedGroup
    let : NormedSpace ℂ V := c.E.hilbert.normedSpace
    let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
    let : ContinuousSub (V →L[ℂ] V) := IsTopologicalAddGroup.to_continuousSub
    let : Ring C(I, V →L[ℂ] V) := ContinuousMap.instRing
    let R : C(I, V →L[ℂ] V) := ContinuousMap.const I (c.representation a)
    let Q := c.pathOperatorRaw P
    let F : C(I, V →L[ℂ] V) := (Q * Q - 1) * R
    have h := c.E.hilbert.sectionOperator_mem_compact F (fun t => (P t).property.2.2.1 a)
    change (c.E.hilbert.sectionOperator Q * c.E.hilbert.sectionOperator Q - 1) *
      c.E.hilbert.sectionOperator R ∈ _
    simpa only [F, c.E.hilbert.sectionOperator_mul, c.E.hilbert.sectionOperator_sub, c.E.hilbert.sectionOperator_one] using h
  compact_adjoint a := by
    let : NormedAddCommGroup V := c.E.hilbert.normedGroup
    let : NormedSpace ℂ V := c.E.hilbert.normedSpace
    let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
    let : ContinuousSub (V →L[ℂ] V) := IsTopologicalAddGroup.to_continuousSub
    let : Ring C(I, V →L[ℂ] V) := ContinuousMap.instRing
    change ((c.E.hilbert.sectionAdjointable (c.pathOperator P)).val -
      (c.E.hilbert.sectionHilbertModule (J := I)).adjointVal
        (c.E.hilbert.sectionAdjointable (c.pathOperator P))) * c.sectionRepresentation a ∈ _
    rw [c.sectionAdjointStar]
    let R : C(I, V →L[ℂ] V) := ContinuousMap.const I (c.representation a)
    let Q := c.pathOperatorRaw P
    let Q' := c.pathAdjointRaw P
    let F : C(I, V →L[ℂ] V) := (Q - Q') * R
    have h := c.E.hilbert.sectionOperator_mem_compact F (fun t => (P t).property.2.2.2.1 a)
    change (c.E.hilbert.sectionOperator Q - c.E.hilbert.sectionOperator Q') *
      c.E.hilbert.sectionOperator R ∈ _
    simpa only [F, c.E.hilbert.sectionOperator_mul, c.E.hilbert.sectionOperator_sub] using h
  compact_equivariance g a := pathOperatorCompactEquivariance c P g a

end Bost.Analytic.KasparovCycle

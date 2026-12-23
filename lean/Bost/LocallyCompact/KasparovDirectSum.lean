module

public import Bost.Analytic.HilbertModuleDiagonal
public import Bost.Analytic.HilbertModuleSeparable
public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.EquivariantLinking

@[expose] public section

noncomputable section
open TopologicalSpace
open scoped CStarAlgebra

set_option backward.isDefEq.respectTransparency false

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

namespace EquivariantHilbertModule

variable (E F : EquivariantHilbertModule β)
local notation "D" => HilbertModule.directSumEquivariant E F
local notation "C" => E.hilbert.directSumCoordinates F.hilbert
abbrev diagonalOperatorOnEquivariantSum :
    ((E.hilbert.V →L[ℂ] E.hilbert.V) × (F.hilbert.V →L[ℂ] F.hilbert.V)) →ₐ[ℂ]
      ((D).hilbert.V →L[ℂ] (D).hilbert.V) :=
  E.hilbert.diagonalOperatorAlgHom F.hilbert
local notation "Σ" => E.diagonalOperatorOnEquivariantSum F

omit [TopologicalSpace G] in
theorem translateMap_diagonalOperator (g : G) (T : E.hilbert.V →L[ℂ] E.hilbert.V)
    (S : F.hilbert.V →L[ℂ] F.hilbert.V) :
    (D).translateMap g ((Σ) (T,S)) = (Σ) (E.translateMap g T,F.translateMap g S) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  rfl

end EquivariantHilbertModule

namespace KasparovCycle

variable (c d : KasparovCycle α β)
local notation "D" => HilbertModule.directSumEquivariant c.E d.E
local notation "Σ" => c.E.diagonalOperatorOnEquivariantSum d.E

local instance diagonalLeftStar : Star c.E.hilbert.adjointable :=
  (HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable c.E.hilbert).toStar

local instance diagonalRightStar : Star d.E.hilbert.adjointable :=
  (HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable d.E.hilbert).toStar

local instance diagonalPairStar : Star (c.E.hilbert.adjointable × d.E.hilbert.adjointable) :=
  ⟨fun x => (star x.1, star x.2)⟩

local instance diagonalSumStar : Star (D).hilbert.adjointable :=
  (HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (D).hilbert).toStar

local instance diagonalSumCStar : CStarAlgebra (D).hilbert.adjointable := (D).hilbert.complexAdjointable

abbrev diagonalAdjointableOnCycleSum :
    (c.E.hilbert.adjointable × d.E.hilbert.adjointable) →⋆ₐ[ℂ] (D).hilbert.adjointable :=
  c.E.hilbert.diagonalAdjointable d.E.hilbert
local notation "S" => c.diagonalAdjointableOnCycleSum d

def representationPair : A →⋆ₙₐ[ℂ] (c.E.hilbert.adjointable × d.E.hilbert.adjointable) where
  toFun a := (⟨c.representation a,c.representation (star a),c.representation_star a⟩,
    ⟨d.representation a,d.representation (star a),d.representation_star a⟩)
  map_add' a b := Prod.ext (Subtype.ext (map_add c.representation a b)) (Subtype.ext (map_add d.representation a b))
  map_zero' := Prod.ext (Subtype.ext (map_zero c.representation)) (Subtype.ext (map_zero d.representation))
  map_smul' z a := Prod.ext (Subtype.ext (map_smul c.representation z a)) (Subtype.ext (map_smul d.representation z a))
  map_mul' a b := Prod.ext (Subtype.ext (map_mul c.representation a b)) (Subtype.ext (map_mul d.representation a b))
  map_star' a := Prod.ext
    (Subtype.ext ((c.E.hilbert.isAdjoint_star _).unique (c.representation_star a)).symm)
    (Subtype.ext ((d.E.hilbert.isAdjoint_star _).unique (d.representation_star a)).symm)

omit [TopologicalSpace G] in
theorem diagonalRepresentation_eq (a : A) :
    (Σ) (c.representation a,d.representation a) =
      (S ((c.representationPair d) a)).val := rfl

omit [TopologicalSpace G] in
theorem diagonal_representation_bound (a : A) :
    ‖(Σ) (c.representation a,d.representation a)‖ ≤ ‖a‖ := by
  let f : A →⋆ₙₐ[ℂ] (D).hilbert.adjointable :=
    (S).toNonUnitalStarAlgHom.comp (c.representationPair d)
  rw [c.diagonalRepresentation_eq d]
  exact NonUnitalStarAlgHom.norm_apply_le f a

omit [TopologicalSpace G] in
theorem diagonal_representation_equivariant (g : G) (a : A) :
    (D).translateMap g ((Σ) (c.representation a,d.representation a)) =
      (Σ) (c.representation (α g a),d.representation (α g a)) := by
  rw [c.E.translateMap_diagonalOperator d.E,c.representation_equivariant,d.representation_equivariant]

omit [TopologicalSpace G] in
theorem diagonal_countablyGenerated [SeparableSpace B] : (D).hilbert.CountablyGenerated := by
  let : SeparableSpace c.E.hilbert.V := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
  let : SeparableSpace d.E.hilbert.V := d.E.hilbert.separableSpace_of_countablyGenerated d.countablyGenerated
  let F := c.E.hilbert.directSumCoordinates d.E.hilbert
  let : SeparableSpace (D).hilbert.V := F.symm.surjective.denseRange.separableSpace
    (c.E.hilbert.continuous_directSumCoordinates_symm d.E.hilbert)
  exact (D).hilbert.countablyGenerated_of_separableSpace

omit [TopologicalSpace G] in
theorem diagonal_compact_commutator (a : A) :
    ((Σ) (c.operator.val,d.operator.val)*(Σ) (c.representation a,d.representation a)-
      (Σ) (c.representation a,d.representation a)*(Σ) (c.operator.val,d.operator.val)) ∈
        (D).hilbert.compactOperators := by
  rw [← map_mul,← map_mul,← map_sub]
  exact c.E.hilbert.diagonalOperator_mem_compact d.E.hilbert (c.compact_commutator a) (d.compact_commutator a)

omit [TopologicalSpace G] in
theorem diagonal_compact_square (a : A) :
    (((Σ) (c.operator.val,d.operator.val)*(Σ) (c.operator.val,d.operator.val)-1)*
      (Σ) (c.representation a,d.representation a)) ∈ (D).hilbert.compactOperators := by
  let T : (c.E.hilbert.V →L[ℂ] c.E.hilbert.V) × (d.E.hilbert.V →L[ℂ] d.E.hilbert.V) :=
    (c.operator.val,d.operator.val)
  let R : (c.E.hilbert.V →L[ℂ] c.E.hilbert.V) × (d.E.hilbert.V →L[ℂ] d.E.hilbert.V) :=
    (c.representation a,d.representation a)
  have h : (Σ) ((T*T-1)*R) ∈ (D).hilbert.compactOperators :=
    c.E.hilbert.diagonalOperator_mem_compact d.E.hilbert (c.compact_square a) (d.compact_square a)
  rw [map_mul,map_sub,map_mul,map_one] at h
  exact h

omit [TopologicalSpace G] in
theorem diagonal_compact_adjoint (a : A) :
    (((S) (c.operator,d.operator)).val-(star ((S) (c.operator,d.operator))).val)*
      (Σ) (c.representation a,d.representation a) ∈ (D).hilbert.compactOperators := by
  rw [← map_star]
  change (((Σ) (c.operator.val,d.operator.val)-(Σ) ((star c.operator).val,(star d.operator).val))*
    (Σ) (c.representation a,d.representation a)) ∈ (D).hilbert.compactOperators
  rw [← map_sub,← map_mul]
  exact c.E.hilbert.diagonalOperator_mem_compact d.E.hilbert (c.compact_adjoint a) (d.compact_adjoint a)

omit [TopologicalSpace G] in
theorem diagonal_compact_equivariance (g : G) (a : A) :
    (((D).translateMap g ((Σ) (c.operator.val,d.operator.val))-(Σ) (c.operator.val,d.operator.val))*
      (Σ) (c.representation a,d.representation a)) ∈ (D).hilbert.compactOperators := by
  rw [c.E.translateMap_diagonalOperator d.E,← map_sub,← map_mul]
  exact c.E.hilbert.diagonalOperator_mem_compact d.E.hilbert (c.compact_equivariance g a) (d.compact_equivariance g a)

theorem map_diagonal_operator_odd {R T : Type*} [Ring R] [Ring T] (f : R →+* T)
    (p q : R) (h : p*q = -(q*p)) : f p*f q = -(f q*f p) := by
  rw [← map_mul,← map_mul,← map_neg,h]

def diagonalCycle [SeparableSpace B] : KasparovCycle α β where
  E := (D)
  countablyGenerated := c.diagonal_countablyGenerated d
  grading := S (c.grading,d.grading)
  grading_star := by rw [← map_star]; exact congrArg S (Prod.ext c.grading_star d.grading_star)
  grading_square := by rw [← map_mul, ← (S).map_one]; exact congrArg S (Prod.ext c.grading_square d.grading_square)
  grading_equivariant g := by
    apply Subtype.ext
    change (D).translateMap g ((Σ) (c.grading.val,d.grading.val)) = (Σ) (c.grading.val,d.grading.val)
    rw [c.E.translateMap_diagonalOperator d.E, show c.E.translateMap g c.grading.val = _ from congrArg Subtype.val (c.grading_equivariant g),
      show d.E.translateMap g d.grading.val = _ from congrArg Subtype.val (d.grading_equivariant g)]
  representation := (Σ).toNonUnitalAlgHom.comp (c.representation.prod d.representation)
  representation_star a := c.E.hilbert.diagonalOperator_isAdjoint d.E.hilbert
    (c.representation_star a) (d.representation_star a)
  representation_bound := c.diagonal_representation_bound d
  representation_even a := by
    change (Σ) (c.grading.val,d.grading.val) * (Σ) (c.representation a,d.representation a) =
      (Σ) (c.representation a,d.representation a) * (Σ) (c.grading.val,d.grading.val)
    rw [← map_mul,← map_mul]
    exact congrArg (Σ) (Prod.ext (c.representation_even a) (d.representation_even a))
  representation_equivariant := c.diagonal_representation_equivariant d
  operator := S (c.operator,d.operator)
  operator_odd := by
    let : Ring (D).hilbert.adjointable := (D).hilbert.adjointableRing
    exact map_diagonal_operator_odd (S).toAlgHom.toRingHom (c.grading,d.grading) (c.operator,d.operator)
      (Prod.ext c.operator_odd d.operator_odd)
  compact_commutator := c.diagonal_compact_commutator d
  compact_square := c.diagonal_compact_square d
  compact_adjoint := c.diagonal_compact_adjoint d
  compact_equivariance := c.diagonal_compact_equivariance d

end KasparovCycle

namespace ContinuousKasparovCycle

variable (c d : ContinuousKasparovCycle α β) [SeparableSpace B]

def diagonalCycle : ContinuousKasparovCycle α β where
  toKasparovCycle := c.toKasparovCycle.diagonalCycle d.toKasparovCycle
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := by
    let := c.continuous_module
    let := d.continuous_module
    exact inferInstanceAs (HilbertModule.directSumEquivariant c.E d.E).StronglyContinuous
  continuous_equivariance_defect a := by
    let M := c.E.hilbert
    let N := d.E.hilbert
    let X := (HilbertModule.directSumEquivariant c.E d.E).hilbert
    let F : ((M.V →L[ℂ] M.V) × (N.V →L[ℂ] N.V)) →ₐ[ℂ] (X.V →L[ℂ] X.V) :=
      M.diagonalOperatorAlgHom N
    have h := (M.diagonalOperatorCLM N).continuous.comp
      ((c.continuous_equivariance_defect a).prodMk (d.continuous_equivariance_defect a))
    refine h.congr fun g => ?_
    change F (((c.E.translateMap g c.operator.val-c.operator.val)*c.representation a),
      ((d.E.translateMap g d.operator.val-d.operator.val)*d.representation a)) =
      (((HilbertModule.directSumEquivariant c.E d.E).translateMap g (F (c.operator.val,d.operator.val))-
        F (c.operator.val,d.operator.val))*F (c.representation a,d.representation a))
    rw [c.E.translateMap_diagonalOperator d.E,← map_sub,← map_mul]
    rfl

end ContinuousKasparovCycle

end Bost.Analytic

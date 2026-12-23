module

public import Bost.KK.Group.Section

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK

open Analytic Statement
open Bost.KK.Group

universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (c : ContinuousKasparovCycle.{_, 0, _, _, w} α β)

local notation "M" => c.E.hilbert
local notation "V" => c.E.hilbert.V

structure RepresentationPath where
  repr : A →ₙₐ[𝕜] C(I, V →L[𝕜] V)
  repr_star (a : A) (t : I) : (M).IsAdjoint (repr a t) (repr (star a) t)
  repr_bound (a : A) (t : I) : ‖repr a t‖ ≤ ‖a‖
  repr_even (a : A) (t : I) : c.grading.val * repr a t = repr a t * c.grading.val
  repr_equivariant (g : G) (a : A) (t : I) : c.E.translateMap g (repr a t) = repr (α g a) t
  compact_commutator (a : A) (t : I) :
    c.operator.val * repr a t - repr a t * c.operator.val ∈ (M).compactOperators
  compact_square (a : A) (t : I) : (c.operator.val * c.operator.val - 1) * repr a t ∈ (M).compactOperators
  compact_adjoint (a : A) (t : I) : (c.operator.val - (star c.operator).val) * repr a t ∈ (M).compactOperators
  compact_equivariance (g : G) (a : A) (t : I) :
    (c.E.translateMap g c.operator.val - c.operator.val) * repr a t ∈ (M).compactOperators
  continuous_defect (a : A) : Continuous fun p : G × I =>
    (c.E.translateMap p.1 c.operator.val - c.operator.val) * repr a p.2

namespace RepresentationPath

variable {c} (R : RepresentationPath c)


def pointRepresentation (t : I) : A →ₙₐ[𝕜] (V →L[𝕜] V) where
  toFun a := R.repr a t
  map_zero' := congrArg (fun f : C(I, V →L[𝕜] V) => f t) (map_zero R.repr)
  map_add' a b := congrArg (fun f : C(I, V →L[𝕜] V) => f t) (map_add R.repr a b)
  map_mul' a b := congrArg (fun f : C(I, V →L[𝕜] V) => f t) (map_mul R.repr a b)
  map_smul' r a := congrArg (fun f : C(I, V →L[𝕜] V) => f t) (map_smul R.repr r a)

abbrev pointKasparovCycle (t : I) : KasparovCycle.{w} α β where
  E := c.E
  countablyGenerated := c.countablyGenerated
  grading := c.grading
  grading_star := c.grading_star
  grading_square := c.grading_square
  grading_equivariant := c.grading_equivariant
  representation := R.pointRepresentation t
  representation_star a := R.repr_star a t
  representation_bound a := R.repr_bound a t
  representation_even a := R.repr_even a t
  representation_equivariant g a := R.repr_equivariant g a t
  operator := c.operator
  operator_odd := c.operator_odd
  compact_commutator a := R.compact_commutator a t
  compact_square a := R.compact_square a t
  compact_adjoint a := R.compact_adjoint a t
  compact_equivariance g a := R.compact_equivariance g a t

private theorem continuous_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (F : X × Y → Z) (hF : Continuous F) (y : Y) : Continuous fun x => F (x,y) :=
  hF.comp (continuous_id.prodMk continuous_const)

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem pointContinuity (t : I) (a : A) : Continuous fun g : G =>
    (c.E.translateMap g c.operator.val - c.operator.val) * R.pointRepresentation t a := by
  change Continuous fun g : G => (c.E.translateMap g c.operator.val - c.operator.val) * R.repr a t
  exact continuous_slice (fun q : G × I => (c.E.translateMap q.1 c.operator.val - c.operator.val) * R.repr a q.2)
    (R.continuous_defect a) t

def pointCycle (t : I) : ContinuousKasparovCycle.{_, 0, _, _, w} α β where
  toKasparovCycle := R.pointKasparovCycle t
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect := R.pointContinuity t

local notation "U" => C(I, V)

def sectionRepr : A →ₙₐ[𝕜] (U →L[𝕜] U) where
  toFun a := sectionOperator M (R.repr a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_mul' a b := by rw [map_mul, sectionOperator_mul]
  map_smul' r a := by rw [map_smul, map_smul]; rfl

abbrev pathKasparovCycle : KasparovCycle.{w} α (sectionAction (J := I) β) where
  E := sectionEquivariantModule c.E (J := I)
  countablyGenerated := section_countablyGenerated M c.countablyGenerated
  grading := sectionAdjointable M (ContinuousMap.const I c.grading)
  grading_star := by
    apply Subtype.ext
    change (sectionModule M (J := I)).adjointVal (sectionAdjointable M (ContinuousMap.const I c.grading)) = _
    rw [sectionAdjointStar]
    exact congrArg (fun F => (sectionAdjointable M F).val) (ContinuousMap.ext fun _ => c.grading_star)
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val c.grading_square) (x t))
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) (x t))
  representation := R.sectionRepr
  representation_star a x y := ContinuousMap.ext fun t => R.repr_star a t (x t) (y t)
  representation_bound a := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
    intro x
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t => ?_
    exact ((R.repr a t).le_of_opNorm_le (R.repr_bound a t) (x t)).trans
      (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg a))
  representation_even a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (R.repr_even a t) (x t)
  representation_equivariant g a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (R.repr_equivariant g a t) (x t)
  operator := sectionAdjointable M (ContinuousMap.const I c.operator)
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val c.operator_odd) (x t))
  compact_commutator a := by
    let F := ContinuousMap.const I c.operator.val
    have h := sectionOperator_mem_compact M (F * R.repr a - R.repr a * F) (R.compact_commutator a)
    change (sectionOperator M F * sectionOperator M (R.repr a) - sectionOperator M (R.repr a) * sectionOperator M F) ∈ _
    simpa only [map_sub, sectionOperator_mul] using h
  compact_square a := by
    let F := ContinuousMap.const I c.operator.val
    have h := sectionOperator_mem_compact M ((F*F-1) * R.repr a) (R.compact_square a)
    change ((sectionOperator M F * sectionOperator M F - 1) * sectionOperator M (R.repr a)) ∈ _
    simpa only [map_sub, sectionOperator_mul, sectionOperator_one] using h
  compact_adjoint a := by
    change ((sectionAdjointable M (ContinuousMap.const I c.operator)).val -
      (sectionModule M (J := I)).adjointVal (sectionAdjointable M (ContinuousMap.const I c.operator))) *
      sectionOperator M (R.repr a) ∈ _
    rw [sectionAdjointStar]
    let F := ContinuousMap.const I c.operator.val
    let F' := ContinuousMap.const I (star c.operator).val
    have h := sectionOperator_mem_compact M ((F-F') * R.repr a) (R.compact_adjoint a)
    change (sectionOperator M F - sectionOperator M F') * sectionOperator M (R.repr a) ∈ _
    simpa only [map_sub, sectionOperator_mul] using h
  compact_equivariance g a := by
    let F := ContinuousMap.const I c.operator.val
    let Fg := ContinuousMap.const I (c.E.translateMap g c.operator.val)
    have h := sectionOperator_mem_compact M ((Fg-F) * R.repr a) (R.compact_equivariance g a)
    change ((sectionEquivariantModule c.E (J := I)).translateMap g (sectionOperator M F) -
      sectionOperator M F) * sectionOperator M (R.repr a) ∈ _
    have he : (sectionEquivariantModule c.E (J := I)).translateMap g (sectionOperator M F) = sectionOperator M Fg :=
      ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
    rw [he]
    simpa only [map_sub, sectionOperator_mul] using h

omit [CStarRing A] in
theorem pathContinuity (a : A) : Continuous fun g : G =>
    (R.pathKasparovCycle.E.translateMap g R.pathKasparovCycle.operator.val - R.pathKasparovCycle.operator.val) *
      R.pathKasparovCycle.representation a := by
  let F : C(G × I, V →L[𝕜] V) := ⟨fun z =>
    (c.E.translateMap z.1 c.operator.val - c.operator.val) * R.repr a z.2, R.continuous_defect a⟩
  exact ((sectionOperator M (J := I)).continuous.comp F.curry.continuous).congr fun g =>
    ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl

def pathCycle : ContinuousKasparovCycle.{_, 0, _, _, w} α (sectionAction (J := I) β) where
  toKasparovCycle := R.pathKasparovCycle
  continuous_domain := c.continuous_domain
  continuous_codomain := stronglyContinuous_sectionAction c
  continuous_module := stronglyContinuous_sectionModule c
  continuous_equivariance_defect := R.pathContinuity

def evaluation (t : I) : KasparovFiberEvaluation R.pathCycle.toKasparovCycle t (R.pointCycle t).toKasparovCycle where
  map := (show C(I, V) →L[𝕜] V from ContinuousMap.evalCLM 𝕜 t)
  dense := fun x => subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

def homotopy : ContinuousKasparovHomotopy (R.pointCycle 0) (R.pointCycle 1) where
  pathCycle := R.pathCycle
  start := R.evaluation 0
  finish := R.evaluation 1

end RepresentationPath

end Bost.KK

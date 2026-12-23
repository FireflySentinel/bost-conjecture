module

public import Bost.KK.Group.Order
public import Bost.Analytic.KasparovHomotopy
public import Bost.Analytic.ContinuousSectionSpan
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open ContinuousLinearMap Set

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement

section Module

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)
  {J : Type*} [TopologicalSpace J] [CompactSpace J]

def sectionInner (x y : C(J, M.V)) : C(J, B) :=
  ⟨fun t => M.inner (x t) (y t), M.continuous_pairing.comp (x.continuous.prodMk y.continuous)⟩

omit [CompactSpace J] in
@[simp] theorem sectionInner_apply (x y : C(J, M.V)) (t : J) :
    sectionInner M x y t = M.inner (x t) (y t) := rfl

theorem sectionInner_norm_le (x y : C(J, M.V)) : ‖sectionInner M x y‖ ≤ ‖x‖ * ‖y‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun t =>
    (M.inner_bound (x t) (y t)).trans
      (mul_le_mul (x.norm_coe_le_norm t) (y.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

theorem sectionInner_norm_self (x : C(J, M.V)) : ‖sectionInner M x x‖ = ‖x‖ ^ 2 := by
  refine le_antisymm ((sectionInner_norm_le M x x).trans_eq (pow_two _).symm) ?_
  have hb : ‖x‖ ≤ Real.sqrt ‖sectionInner M x x‖ :=
    (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (norm_nonneg _), ← M.inner_norm]
      exact (sectionInner M x x).norm_coe_le_norm t
  exact (pow_le_pow_left₀ (norm_nonneg _) hb _).trans_eq (Real.sq_sqrt (norm_nonneg _))

def sectionRightFun (b : C(J, B)) (x : C(J, M.V)) : C(J, M.V) :=
  ⟨fun t => M.right (b t) (x t), (M.right.continuous.comp b.continuous).clm_apply x.continuous⟩

omit [StarModule 𝕜 B] [CompactSpace J] in
@[simp] theorem sectionRightFun_apply (b : C(J, B)) (x : C(J, M.V)) (t : J) :
    sectionRightFun M b x t = M.right (b t) (x t) := rfl

omit [StarModule 𝕜 B] in
theorem sectionRight_norm (b : C(J, B)) (x : C(J, M.V)) :
    ‖sectionRightFun M b x‖ ≤ ‖b‖ * ‖x‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t =>
    (M.right_bound (b t) (x t)).trans
      (mul_le_mul (b.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def sectionRightOn (b : C(J, B)) : C(J, M.V) →L[𝕜] C(J, M.V) :=
  ({ toFun := sectionRightFun M b
     map_add' x y := ContinuousMap.ext fun t => map_add (M.right (b t)) (x t) (y t)
     map_smul' r x := ContinuousMap.ext fun t => map_smul (M.right (b t)) r (x t) } :
       C(J, M.V) →ₗ[𝕜] C(J, M.V)).mkContinuous ‖b‖ (sectionRight_norm M b)

def sectionRight : C(J, B) →L[𝕜] (C(J, M.V) →L[𝕜] C(J, M.V)) :=
  ({ toFun := sectionRightOn M
     map_add' b d := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
       DFunLike.congr_fun (map_add M.right (b t) (d t)) (x t)
     map_smul' r b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
       DFunLike.congr_fun (map_smul M.right r (b t)) (x t) } :
    C(J, B) →ₗ[𝕜] (C(J, M.V) →L[𝕜] C(J, M.V))).mkContinuous 1 fun b => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (sectionRight_norm M b)

def sectionOperatorOn (F : C(J, M.V →L[𝕜] M.V)) : C(J, M.V) →L[𝕜] C(J, M.V) := by
  let L : C(J, M.V) →ₗ[𝕜] C(J, M.V) :=
    { toFun x := ⟨fun t => F t (x t), F.continuous.clm_apply x.continuous⟩
      map_add' x y := ContinuousMap.ext fun t => map_add (F t) (x t) (y t)
      map_smul' a x := ContinuousMap.ext fun t => map_smul (F t) a (x t) }
  refine L.mkContinuous ‖F‖ (fun x => ?_)
  refine (ContinuousMap.norm_le (L x) (mul_nonneg (norm_nonneg F) (norm_nonneg x))).mpr fun t => ?_
  exact ((F t).le_opNorm (x t)).trans (mul_le_mul (F.norm_coe_le_norm t) (x.norm_coe_le_norm t)
    (norm_nonneg _) (norm_nonneg _))

omit [StarModule 𝕜 B] in
@[simp] theorem sectionOperatorOn_apply (F : C(J, M.V →L[𝕜] M.V)) (x : C(J, M.V)) (t : J) :
    sectionOperatorOn M F x t = F t (x t) := rfl

def sectionOperator : C(J, M.V →L[𝕜] M.V) →L[𝕜] (C(J, M.V) →L[𝕜] C(J, M.V)) := by
  let L : C(J, M.V →L[𝕜] M.V) →ₗ[𝕜] (C(J, M.V) →L[𝕜] C(J, M.V)) :=
    { toFun := sectionOperatorOn M
      map_add' F H := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
        show (F t + H t) (x t) = F t (x t) + (H t) (x t) from rfl
      map_smul' a F := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
        show (a • F t) (x t) = a • (F t) (x t) from rfl }
  refine LinearMap.mkContinuous (E := C(J, M.V →L[𝕜] M.V)) (F := C(J, M.V) →L[𝕜] C(J, M.V))
    (σ := RingHom.id 𝕜) L 1 (fun F => ?_)
  rw [one_mul]
  change ‖sectionOperatorOn M F‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro x
  apply (ContinuousMap.norm_le (sectionOperatorOn M F x)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro t
  exact ((F t).le_opNorm (x t)).trans
    (mul_le_mul (F.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

omit [StarModule 𝕜 B] in
@[simp] theorem sectionOperator_apply (F : C(J, M.V →L[𝕜] M.V)) (x : C(J, M.V)) (t : J) :
    sectionOperator M F x t = F t (x t) := rfl

omit [StarModule 𝕜 B] in
theorem sectionOperator_mul (F H : C(J, M.V →L[𝕜] M.V)) :
    sectionOperator M (F * H) = sectionOperator M F * sectionOperator M H :=
  ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

omit [StarModule 𝕜 B] in
@[simp] theorem sectionOperator_one : sectionOperator M (1 : C(J, M.V →L[𝕜] M.V)) = 1 :=
  ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

abbrev sectionModule : HilbertModule 𝕜 C(J, B) where
  V := C(J, M.V)
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := sectionRight M
  right_mul b d x := ContinuousMap.ext fun t => M.right_mul (b t) (d t) (x t)
  right_bound := sectionRight_norm M
  inner := sectionInner M
  inner_add x y z := ContinuousMap.ext fun t => M.inner_add (x t) (y t) (z t)
  inner_smul r x y := ContinuousMap.ext fun t => M.inner_smul r (x t) (y t)
  inner_right x y b := ContinuousMap.ext fun t => M.inner_right (x t) (y t) (b t)
  inner_star x y := ContinuousMap.ext fun t => M.inner_star (x t) (y t)
  inner_positive x :=
    exists_continuous_sqrt 𝕜 (sectionInner M x x) fun t => M.inner_positive (x t)
  inner_norm := sectionInner_norm_self M
  inner_bound := sectionInner_norm_le M

def sectionAdjointable (F : C(J, M.adjointable)) : (sectionModule M (J := J)).adjointable := by
  let T : C(J, M.V →L[𝕜] M.V) := ⟨fun t => (F t).val, continuous_subtype_val.comp F.continuous⟩
  let R : C(J, M.V →L[𝕜] M.V) :=
    ⟨fun t => (star (F t)).val, continuous_subtype_val.comp (continuous_star.comp F.continuous)⟩
  exact ⟨sectionOperator M T, sectionOperator M R,
    fun x y => ContinuousMap.ext fun t => M.isAdjoint_star (F t) (x t) (y t)⟩

@[simp] theorem sectionAdjointable_apply (F : C(J, M.adjointable)) (x : C(J, M.V)) (t : J) :
    (sectionAdjointable M F).val x t = (F t).val (x t) := rfl

variable [T2Space J]

theorem section_countablyGenerated (h : M.CountablyGenerated) :
    (sectionModule M (J := J)).CountablyGenerated := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun n => ContinuousMap.const J (x n), ?_⟩
  let K : Submodule 𝕜 M.V := Submodule.span 𝕜 {z | ∃ (n : ℕ) (b : B), M.right b (x n) = z}
  let L : Submodule 𝕜 C(J, M.V) :=
    Submodule.span 𝕜 {p | ∃ (n : ℕ) (b : C(J, B)), sectionRightFun M b (ContinuousMap.const J (x n)) = p}
  change Dense (L : Set C(J, M.V))
  refine (dense_weightedConstants (𝕜 := 𝕜) (J := J) (K := K) hx).mono ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, f, rfl⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, b, rfl⟩ := hz
    apply Submodule.subset_span
    refine ⟨n, weightedConstant f b, ContinuousMap.ext fun t => ?_⟩
    change M.right (f t • b) (x n) = f t • M.right b (x n)
    exact DFunLike.congr_fun (map_smul M.right (f t) b) (x n)
  | zero => rw [map_zero]; exact L.zero_mem
  | add z w hz hw hzl hwl => rw [map_add]; exact L.add_mem hzl hwl
  | smul r z hz hzl => rw [map_smul]; exact L.smul_mem r hzl

def weightedOperator (f : C(J, 𝕜)) :
    (M.V →L[𝕜] M.V) →L[𝕜] (C(J, M.V) →L[𝕜] C(J, M.V)) :=
  (sectionOperator M).comp ((weightedConstant f).mkContinuous ‖f‖ fun _ =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)))

theorem weightedOperator_rankOne (f : C(J, 𝕜)) (x y : M.V) :
    weightedOperator M f (M.rankOne x y) =
      (sectionModule M (J := J)).rankOne (weightedConstant f x) (ContinuousMap.const J y) := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousMap.ext
  intro t
  change f t • M.rankOne x y (p t) = M.right (M.inner y (p t)) (f t • x)
  rw [M.rankOne_apply, map_smul]

theorem weightedOperator_compact (f : C(J, 𝕜)) {T : M.V →L[𝕜] M.V} (h : T ∈ M.compactOperators) :
    weightedOperator M f T ∈ (sectionModule M (J := J)).compactOperators :=
  M.mapsTo_compact (sectionModule M (J := J)) (weightedOperator M f) (fun x y => by
    rw [weightedOperator_rankOne]
    exact (sectionModule M (J := J)).rankOne_mem_compact _ _) h

def compactSectionInclusion : C(J, M.compactOperators) →L[𝕜] C(J, M.V →L[𝕜] M.V) := by
  let L : C(J, M.compactOperators) →ₗ[𝕜] C(J, M.V →L[𝕜] M.V) :=
    { toFun F := ⟨fun t => (F t).val, continuous_subtype_val.comp F.continuous⟩
      map_add' _ _ := ContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousMap.ext fun _ => rfl }
  refine LinearMap.mkContinuous (E := C(J, M.compactOperators)) (F := C(J, M.V →L[𝕜] M.V))
    (σ := RingHom.id 𝕜) L 1 (fun F => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le (L F) (norm_nonneg F)).mpr F.norm_coe_le_norm

theorem compactSections_act_compact (F : C(J, M.compactOperators)) :
    sectionOperator M (compactSectionInclusion M F) ∈ (sectionModule M (J := J)).compactOperators := by
  let L := (sectionOperator M).comp (compactSectionInclusion M (J := J))
  let D := (sectionModule M (J := J)).compactOperators
  let S : Submodule 𝕜 C(J, M.compactOperators) := D.comap L.toLinearMap
  have hS : IsClosed (S : Set C(J, M.compactOperators)) :=
    (sectionModule M (J := J)).isClosed_compactOperators.preimage L.continuous
  let W := Submodule.span 𝕜 {p : C(J, M.compactOperators) | ∃ (v : M.compactOperators)
      (_ : v ∈ univ) (f : C(J, 𝕜)), weightedConstant f v = p}
  have hd : Dense (W : Set C(J, M.compactOperators)) := dense_weightedConstants dense_univ
  have hW : W ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨v, _, f, rfl⟩
    change weightedOperator M f v.val ∈ D
    exact weightedOperator_compact M f v.property)
  change F ∈ S
  exact closure_minimal hW hS (hd F)

theorem sectionOperator_mem_compact (F : C(J, M.V →L[𝕜] M.V))
    (hF : ∀ t, F t ∈ M.compactOperators) :
    sectionOperator M F ∈ (sectionModule M (J := J)).compactOperators := by
  let T : C(J, M.compactOperators) := ⟨fun t => ⟨F t, hF t⟩, F.continuous.subtype_mk _⟩
  have he : compactSectionInclusion M T = F := ContinuousMap.ext fun _ => rfl
  rw [← he]
  exact compactSections_act_compact M T

end Module

section Equivariant

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {J : Type*} [TopologicalSpace J] [CompactSpace J] {β : IsometricAction 𝕜 G B}
  (E : EquivariantHilbertModule β)

def sectionVectorAction (g : G) (x : C(J, E.hilbert.V)) : C(J, E.hilbert.V) :=
  ⟨fun t => E.act g (x t), (E.act g).continuous.comp x.continuous⟩

abbrev sectionEquivariantModule : EquivariantHilbertModule (sectionAction (J := J) β) where
  hilbert := sectionModule E.hilbert
  act g :=
    { toLinearEquiv :=
        { toFun := sectionVectorAction E g
          invFun := sectionVectorAction E g⁻¹
          left_inv x := ContinuousMap.ext fun t => by
            change E.act g⁻¹ (E.act g (x t)) = x t
            rw [← E.act_mul, inv_mul_cancel, E.act_one]
          right_inv x := ContinuousMap.ext fun t => E.act_inv g (x t)
          map_add' x y := ContinuousMap.ext fun t => map_add (E.act g) (x t) (y t)
          map_smul' r x := ContinuousMap.ext fun t => map_smul (E.act g) r (x t) }
      norm_map' x := by
        change ‖sectionVectorAction E g x‖ = ‖x‖
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t =>
            ((E.act g).norm_map (x t)).trans_le (x.norm_coe_le_norm t)
        · exact (ContinuousMap.norm_le _ (norm_nonneg (sectionVectorAction E g x))).mpr fun t =>
            ((E.act g).norm_map (x t)).symm.trans_le ((sectionVectorAction E g x).norm_coe_le_norm t) }
  act_one x := ContinuousMap.ext fun t => E.act_one (x t)
  act_mul g h x := ContinuousMap.ext fun t => E.act_mul g h (x t)
  act_right g x b := ContinuousMap.ext fun t => E.act_right g (x t) (b t)
  act_inner g x y := ContinuousMap.ext fun t => E.act_inner g (x t) (y t)

@[simp] theorem sectionEquivariantModule_act_apply (g : G) (x : C(J, E.hilbert.V)) (t : J) :
    (sectionEquivariantModule E (J := J)).act g x t = E.act g (x t) := rfl

end Equivariant

section Cycle

open scoped unitInterval


variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

local notation "V" => c.E.hilbert.V
local notation "U" => C(I, c.E.hilbert.V)

def sectionRepresentation : A →ₙₐ[𝕜] (U →L[𝕜] U) where
  toFun a := sectionOperator c.E.hilbert (ContinuousMap.const I (c.representation a))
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

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
@[simp] theorem sectionRepresentation_apply (a : A) (x : U) (t : I) :
    sectionRepresentation c a x t = c.representation a (x t) := rfl

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem sectionRepresentation_bound (a : A) : ‖sectionRepresentation c a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro x
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t => ?_
  exact ((c.representation a).le_of_opNorm_le (c.representation_bound a) (x t)).trans
    (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg a))

omit [CStarRing A] in
theorem sectionAdjointStar (F : C(I, c.E.hilbert.adjointable)) :
    (sectionModule c.E.hilbert (J := I)).adjointVal (sectionAdjointable c.E.hilbert F) =
      (sectionAdjointable c.E.hilbert (star F)).val := by
  apply ((sectionModule c.E.hilbert (J := I)).isAdjoint_adjointVal _).unique
  intro x y
  apply ContinuousMap.ext
  intro t
  exact c.E.hilbert.isAdjoint_star (F t) (x t) (y t)

def pathOperator {F H : c.Operator} (P : Path F H) : C(I, c.E.hilbert.adjointable) :=
  ⟨fun t => (P t).val, continuous_subtype_val.comp P.continuous⟩

def pathOperatorRaw {F H : c.Operator} (P : Path F H) : C(I, V →L[𝕜] V) :=
  ⟨fun t => (pathOperator c P t).val, continuous_subtype_val.comp (pathOperator c P).continuous⟩

def pathAdjointRaw {F H : c.Operator} (P : Path F H) : C(I, V →L[𝕜] V) :=
  ⟨fun t => (star (pathOperator c P t)).val,
    continuous_subtype_val.comp (continuous_star.comp (pathOperator c P).continuous)⟩

local instance pathOperatorNormedGroup : NormedAddCommGroup V := c.E.hilbert.normedGroup
local instance pathOperatorNormedSpace : NormedSpace 𝕜 V := c.E.hilbert.normedSpace
local instance pathOperatorNormedRing : NormedRing (V →L[𝕜] V) := ContinuousLinearMap.toNormedRing
local instance pathOperatorContinuousSub : ContinuousSub (V →L[𝕜] V) :=
  IsTopologicalAddGroup.to_continuousSub

def realizeOperatorHomotopy {F H : c.Operator} (P : Path F H) :
    KasparovCycle α (sectionAction (J := I) β) where
  E := sectionEquivariantModule c.E (J := I)
  countablyGenerated := section_countablyGenerated c.E.hilbert c.countablyGenerated
  grading := sectionAdjointable c.E.hilbert (ContinuousMap.const I c.grading)
  grading_star := by
    apply Subtype.ext
    change (sectionModule c.E.hilbert (J := I)).adjointVal
      (sectionAdjointable c.E.hilbert (ContinuousMap.const I c.grading)) = _
    rw [sectionAdjointStar]
    exact congrArg (fun F => (sectionAdjointable c.E.hilbert F).val)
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
  representation := sectionRepresentation c
  representation_star a := by
    intro x y
    apply ContinuousMap.ext
    intro t
    exact c.representation_star a (x t) (y t)
  representation_bound := sectionRepresentation_bound c
  representation_even a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_even a) (x t)
  representation_equivariant g a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_equivariant g a) (x t)
  operator := sectionAdjointable c.E.hilbert (pathOperator c P)
  operator_odd := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    exact DFunLike.congr_fun (congrArg Subtype.val (P t).property.1) (x t)
  compact_commutator a := by
    let Q : C(I, V →L[𝕜] V) := pathOperatorRaw c P
    let R : C(I, V →L[𝕜] V) := ContinuousMap.const I (c.representation a)
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => Q t * R t - R t * Q t,
        (Q.continuous.mul R.continuous).sub (R.continuous.mul Q.continuous)⟩
    change sectionOperator c.E.hilbert defect ∈ _
    exact sectionOperator_mem_compact c.E.hilbert defect (fun t => (P t).property.2.1 a)
  compact_square a := by
    let Q : C(I, V →L[𝕜] V) := pathOperatorRaw c P
    let R : C(I, V →L[𝕜] V) := ContinuousMap.const I (c.representation a)
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Q t * Q t - (1 : V →L[𝕜] V)) * R t,
        ((Q.continuous.mul Q.continuous).sub continuous_const).mul R.continuous⟩
    change sectionOperator c.E.hilbert defect ∈ _
    exact sectionOperator_mem_compact c.E.hilbert defect (fun t => (P t).property.2.2.1 a)
  compact_adjoint a := by
    change ((sectionAdjointable c.E.hilbert (pathOperator c P)).val -
      (sectionModule c.E.hilbert (J := I)).adjointVal
        (sectionAdjointable c.E.hilbert (pathOperator c P))) * sectionRepresentation c a ∈ _
    rw [sectionAdjointStar]
    let Q : C(I, V →L[𝕜] V) := pathOperatorRaw c P
    let Q' : C(I, V →L[𝕜] V) := pathAdjointRaw c P
    let R : C(I, V →L[𝕜] V) := ContinuousMap.const I (c.representation a)
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Q t - Q' t) * R t, (Q.continuous.sub Q'.continuous).mul R.continuous⟩
    change sectionOperator c.E.hilbert defect ∈ _
    exact sectionOperator_mem_compact c.E.hilbert defect (fun t => (P t).property.2.2.2.1 a)
  compact_equivariance g a := by
    let Q : C(I, V →L[𝕜] V) := pathOperatorRaw c P
    let R : C(I, V →L[𝕜] V) := ContinuousMap.const I (c.representation a)
    let Qg : C(I, V →L[𝕜] V) :=
      ⟨fun t => c.E.translateMap g (Q t), (c.E.translateMap g).continuous.comp Q.continuous⟩
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Qg t - Q t) * R t, (Qg.continuous.sub Q.continuous).mul R.continuous⟩
    have he : (sectionEquivariantModule c.E (J := I)).translateMap g
        (sectionAdjointable c.E.hilbert (pathOperator c P)).val =
        sectionOperator c.E.hilbert Qg :=
      ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
    rw [he]
    change sectionOperator c.E.hilbert defect ∈ _
    exact sectionOperator_mem_compact c.E.hilbert defect (fun t => (P t).property.2.2.2.2 g a)

def realizeOperatorEvaluation {F H : c.Operator} (P : Path F H) (t : I) :
    KasparovFiberEvaluation (realizeOperatorHomotopy c P) t (c.ofOperator (P t)) where
  map := ContinuousMap.evalCLM 𝕜 (M := c.E.hilbert.V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end Cycle

section Continuous

open scoped unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
include c in
theorem stronglyContinuous_sectionAction : (sectionAction (J := I) β).StronglyContinuous := by
  let : β.StronglyContinuous := c.continuous_codomain
  constructor
  intro b
  let f : C(G × I, B) := ⟨fun z => β z.1 (b z.2),
    β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

omit [CStarRing A] in
theorem stronglyContinuous_sectionModule :
    (sectionEquivariantModule c.E (J := I)).StronglyContinuous := by
  let : c.E.StronglyContinuous := c.continuous_module
  constructor
  intro x
  let f : C(G × I, c.E.hilbert.V) := ⟨fun z => c.E.act z.1 (x z.2),
    c.E.continuous_act.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

def realizeContinuousOperatorPath {F H : c.toKasparovCycle.Operator} (P : Path F H)
    (hP : ∀ a, Continuous fun z : G × I =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a) :
    ContinuousKasparovCycle α (sectionAction (J := I) β) where
  toKasparovCycle := realizeOperatorHomotopy c.toKasparovCycle P
  continuous_domain := c.continuous_domain
  continuous_codomain := stronglyContinuous_sectionAction c
  continuous_module := stronglyContinuous_sectionModule c
  continuous_equivariance_defect a := by
    let Q : C(G × I, c.E.hilbert.V →L[𝕜] c.E.hilbert.V) := ⟨fun z =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a, hP a⟩
    have h := (sectionOperator c.E.hilbert (J := I)).continuous.comp Q.curry.continuous
    apply h.congr
    intro g
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    rfl

def constantHomotopy : ContinuousKasparovHomotopy c c := by
  let F := c.toKasparovCycle.operatorPoint
  let h : Path F F := Path.refl F
  have hC : ∀ a, Continuous fun z : G × I =>
      (c.E.translateMap z.1 (h z.2).val.val - (h z.2).val.val) * c.representation a :=
    fun a => (c.continuous_equivariance_defect a).comp continuous_fst
  refine ⟨realizeContinuousOperatorPath c h hC, ?_, ?_⟩
  · have h₀ := realizeOperatorEvaluation c.toKasparovCycle h 0
    change KasparovFiberEvaluation (realizeOperatorHomotopy c.toKasparovCycle h) 0 c.toKasparovCycle
    simpa only [show h 0 = c.toKasparovCycle.operatorPoint from rfl,
      KasparovCycle.ofOperator_operatorPoint] using h₀
  · have h₁ := realizeOperatorEvaluation c.toKasparovCycle h 1
    change KasparovFiberEvaluation (realizeOperatorHomotopy c.toKasparovCycle h) 1 c.toKasparovCycle
    simpa only [show h 1 = c.toKasparovCycle.operatorPoint from rfl,
      KasparovCycle.ofOperator_operatorPoint] using h₁

end Continuous

end Bost.KK.Group

module

public import Bost.KK.Group.Section
public import Bost.KK.Fiber.EvalHom

@[expose] public section

noncomputable section
open ContinuousLinearMap Set

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement

section PathExtend

open scoped unitInterval


variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (d : ContinuousKasparovCycle α β)

local notation "HM" => d.E.hilbert
local notation "V" => d.E.hilbert.V
local notation "U" => C(I, V)

local instance pathExtendVectorGroup : NormedAddCommGroup V := d.E.hilbert.normedGroup
local instance pathExtendVectorSpace : NormedSpace 𝕜 V := d.E.hilbert.normedSpace
local instance pathExtendOperatorRing : NormedRing (V →L[𝕜] V) := ContinuousLinearMap.toNormedRing
local instance pathExtendOperatorSub : ContinuousSub (V →L[𝕜] V) :=
  IsTopologicalAddGroup.to_continuousSub

abbrev sectionAdjointableStarRing {C : Type*} [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] (N : HilbertModule 𝕜 C) : StarRing N.adjointable :=
  inferInstance

def pathRepFamily (a : C(I, A)) : C(I, V →L[𝕜] V) :=
  ⟨fun t => d.representation (a t),
    (AddMonoidHomClass.continuous_of_bound d.representation 1 fun b => by
      rw [one_mul]; exact d.representation_bound b).comp a.continuous⟩

def pathRepresentation : C(I, A) →ₙₐ[𝕜] (U →L[𝕜] U) where
  toFun a := sectionOperator HM (pathRepFamily d a)
  map_zero' := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => by
    change d.representation 0 (x t) = 0
    rw [map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_add d.representation (a t) (b t)) (x t)
  map_mul' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_mul d.representation (a t) (b t)) (x t)
  map_smul' r a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_smul d.representation r (a t)) (x t)

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
@[simp] theorem pathRepresentation_apply (a : C(I, A)) (x : U) (t : I) :
    pathRepresentation d a x t = d.representation (a t) (x t) := rfl

abbrev pathExtendCycle : KasparovCycle (sectionAction (J := I) α) (sectionAction (J := I) β) where
  E := sectionEquivariantModule d.E (J := I)
  countablyGenerated := section_countablyGenerated HM d.countablyGenerated
  grading := sectionAdjointable HM (ContinuousMap.const I d.grading)
  grading_star := by
    apply Subtype.ext
    change (sectionModule HM (J := I)).adjointVal (sectionAdjointable HM (ContinuousMap.const I d.grading)) = _
    rw [sectionAdjointStar]
    exact congrArg (fun F => (sectionAdjointable HM F).val) (ContinuousMap.ext fun _ => d.grading_star)
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val d.grading_square) (x t))
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val (d.grading_equivariant g)) (x t))
  representation := pathRepresentation d
  representation_star := fun a x y => ContinuousMap.ext fun t => d.representation_star (a t) (x t) (y t)
  representation_bound := fun a => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t =>
      ((d.representation (a t)).le_of_opNorm_le (d.representation_bound (a t)) (x t)).trans
        (mul_le_mul (a.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg a))
  representation_even := fun a => ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (d.representation_even (a t)) (x t)
  representation_equivariant := fun g a => ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (d.representation_equivariant g (a t)) (x t)
  operator := sectionAdjointable HM (ContinuousMap.const I d.operator)
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (congrArg Subtype.val d.operator_odd) (x t))
  compact_commutator := fun a => by
    let R := pathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => Q t*R t-R t*Q t, (Q.continuous.mul R.continuous).sub (R.continuous.mul Q.continuous)⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_commutator (a t))
  compact_square := fun a => by
    let R := pathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Q t*Q t-1)*R t, ((Q.continuous.mul Q.continuous).sub continuous_const).mul R.continuous⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_square (a t))
  compact_adjoint := fun a => by
    change ((sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
      (sectionModule HM (J := I)).adjointVal (sectionAdjointable HM (ContinuousMap.const I d.operator))) *
      pathRepresentation d a ∈ _
    rw [sectionAdjointStar]
    let R := pathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let Q' := ContinuousMap.const I ((HM).adjointVal d.operator)
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Q t-Q' t)*R t, (Q.continuous.sub Q'.continuous).mul R.continuous⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_adjoint (a t))
  compact_equivariance := fun g a => by
    let R := pathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let Qg : C(I, V →L[𝕜] V) :=
      ⟨fun t => d.E.translateMap g (Q t), (d.E.translateMap g).continuous.comp Q.continuous⟩
    let defect : C(I, V →L[𝕜] V) :=
      ⟨fun t => (Qg t-Q t)*R t, (Qg.continuous.sub Q.continuous).mul R.continuous⟩
    have he : (sectionEquivariantModule d.E (J := I)).translateMap g
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val = sectionOperator HM Qg :=
      ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
    change ((sectionEquivariantModule d.E (J := I)).translateMap g
      (sectionAdjointable HM (ContinuousMap.const I d.operator)).val - sectionOperator HM Q) * sectionOperator HM R ∈ _
    rw [he]
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_equivariance g (a t))

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem pathExtend_defect_joint : Continuous fun z : G × A =>
    (d.E.translateMap z.1 d.operator.val - d.operator.val) * d.representation z.2 := by
  apply continuous_prod_of_continuous_lipschitzWith' _ (2 * ‖d.operator.val‖₊)
  · intro g
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, ← map_sub, NNReal.coe_mul, NNReal.coe_ofNat]
    have hnorm : ‖d.E.translateMap g d.operator.val‖ ≤ ‖d.operator.val‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      rw [EquivariantHilbertModule.translateMap_apply, LinearIsometryEquiv.norm_map]
      calc ‖d.operator.val (d.E.act g⁻¹ x)‖ ≤ ‖d.operator.val‖ * ‖d.E.act g⁻¹ x‖ := d.operator.val.le_opNorm _
        _ = ‖d.operator.val‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
    have hnorm' : ‖d.E.translateMap g d.operator.val - d.operator.val‖ ≤ 2 * ‖d.operator.val‖ := by
      calc _ ≤ ‖d.E.translateMap g d.operator.val‖ + ‖d.operator.val‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    exact (norm_mul_le _ _).trans (mul_le_mul hnorm' (d.representation_bound (a - b))
      (norm_nonneg _) (by positivity))
  · exact d.continuous_equivariance_defect

omit [CStarRing A] in
theorem continuous_pathExtend_defect (a : C(I, A)) : Continuous fun g : G =>
    ((sectionEquivariantModule d.E (J := I)).translateMap g
      (sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val) * pathRepresentation d a := by
  let J : G × I → G × A := fun z => (z.1, a z.2)
  have hJ : Continuous J := continuous_fst.prodMk (a.continuous.comp continuous_snd)
  let D : G × A → (V →L[𝕜] V) := fun z =>
    (d.E.translateMap z.1 d.operator.val - d.operator.val) * d.representation z.2
  have hD : Continuous D := pathExtend_defect_joint d
  let F : C(G × I, V →L[𝕜] V) := ⟨D ∘ J, hD.comp hJ⟩
  have he (g : G) : sectionOperator HM (F.curry g) =
      ((sectionEquivariantModule d.E (J := I)).translateMap g
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
          (sectionAdjointable HM (ContinuousMap.const I d.operator)).val) * pathRepresentation d a := by
    apply ContinuousLinearMap.ext
    intro (x : U)
    apply ContinuousMap.ext
    intro t
    rfl
  exact ((sectionOperator HM (J := I)).continuous.comp F.curry.continuous).congr he

abbrev pathExtend : ContinuousKasparovCycle (sectionAction (J := I) α) (sectionAction (J := I) β) where
  toKasparovCycle := pathExtendCycle d
  continuous_domain := by
    let : α.StronglyContinuous := d.continuous_domain
    constructor
    intro a
    let F : C(G × I, A) := ⟨fun z => α z.1 (a z.2),
      α.continuous_uncurry.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
    exact F.curry.continuous
  continuous_codomain := stronglyContinuous_sectionAction d
  continuous_module := by
    change (sectionEquivariantModule d.E (J := I)).StronglyContinuous
    exact stronglyContinuous_sectionModule d
  continuous_equivariance_defect := continuous_pathExtend_defect d

instance pathExtend_adjointableStarRing : StarRing (pathExtend d).E.hilbert.adjointable :=
  sectionAdjointableStarRing (𝕜:=𝕜) (C:=C(I,B)) (sectionModule HM (J := I))

theorem sectionAdjointable_eq_star {C : Type*} [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] (N : HilbertModule 𝕜 C) (T : N.adjointable)
    (h : N.IsAdjoint T.val T.val) : star T = T :=
  Subtype.ext ((N.isAdjoint_star T).unique h)

theorem pathExtendSA (hd : @star _
    (sectionAdjointableStarRing (𝕜:=𝕜) (C:=B) HM).toStarMul.toInvolutiveStar.toStar d.operator = d.operator) :
    @star _ (pathExtend_adjointableStarRing d).toStarMul.toInvolutiveStar.toStar (pathExtend d).operator =
      (pathExtend d).operator := by
  apply sectionAdjointable_eq_star (𝕜:=𝕜) (C:=C(I,B)) (sectionModule HM (J:=I))
  intro x y
  apply ContinuousMap.ext
  intro t
  have h := d.E.hilbert.isAdjoint_star d.operator
  rw [hd] at h
  exact h (x t) (y t)

def pathExtendEvaluation (t : I) :
    KasparovFiberEvaluation (pathExtend d).toKasparovCycle t (Fiber.evalPullback d t).toKasparovCycle where
  map := ContinuousMap.evalCLM 𝕜 (M := d.E.hilbert.V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end PathExtend

end Bost.KK.Group

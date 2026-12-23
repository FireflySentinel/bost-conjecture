module

public import Bost.KK.Graded.FiberLeft
public import Bost.KK.Group.PathExtend

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.Graded

open Bost.Analytic Bost.KK.Group Bost.Statement ContinuousLinearMap

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Fact (IsCStar ℂ B)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  (d : GradedKasparovCycle κA κB)

local notation "HM" => d.E.hilbert
local notation "V" => d.E.hilbert.V
local notation "U" => C(I,V)

local instance PathExtend_vectorNorm : NormedAddCommGroup (V) := d.E.hilbert.normedGroup
local instance PathExtend_vectorSpace : NormedSpace ℂ (V) := d.E.hilbert.normedSpace
local instance PathExtend_operatorNorm : NormedRing ((V) →L[ℂ] (V)) :=
  ContinuousLinearMap.toNormedRing
local instance PathExtend_operatorSub : ContinuousSub ((V) →L[ℂ] (V)) :=
  IsTopologicalAddGroup.to_continuousSub
local instance gradedPathSourceStar : Star d.E.hilbert.adjointable :=
  d.E.hilbert.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable.toStarMul.toInvolutiveStar.toStar

theorem gradedSectionAdjointStar (F : C(I,(HM).adjointable)) :
    (sectionModule HM (J:=I)).adjointVal (sectionAdjointable HM F) =
      (sectionAdjointable HM (star F)).val := by
  apply ((sectionModule HM (J:=I)).isAdjoint_adjointVal _).unique
  intro x y
  exact ContinuousMap.ext fun t => d.E.hilbert.isAdjoint_star (F t) (x t) (y t)

def gradedPathRepFamily (a : C(I, A)) : C(I, V →L[ℂ] V) :=
  ⟨fun t => d.representation (a t),
    (AddMonoidHomClass.continuous_of_bound d.representation 1 fun b => by
      rw [one_mul]; exact d.representation_bound b).comp a.continuous⟩

def gradedPathRepresentation : C(I, A) →ₙₐ[ℂ] (U →L[ℂ] U) where
  toFun a := sectionOperator HM (gradedPathRepFamily d a)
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

omit [Fact (IsCStar ℂ B)] in
@[simp] theorem gradedPathRepresentation_apply (a : C(I, A)) (x : U) (t : I) :
    gradedPathRepresentation d a x t = d.representation (a t) (x t) := rfl

def gradedPathGrade : U →ₗᵢ[ℂ] U where
  toLinearMap := (sectionOperator HM (ContinuousMap.const I d.grading.toContinuousLinearMap)).toLinearMap
  norm_map' x := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t =>
        (d.grading.norm_map (x t)).trans_le (x.norm_coe_le_norm t)
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        (d.grading.norm_map (x t)).symm.trans_le
          ((sectionOperator HM (ContinuousMap.const I d.grading.toContinuousLinearMap) x).norm_coe_le_norm t)

omit [Fact (IsCStar ℂ B)] in
theorem gradedPathExtend_defect_joint : Continuous fun z : G × A =>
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

theorem continuous_gradedPathExtend_defect (a : C(I, A)) : Continuous fun g : G =>
    ((sectionEquivariantModule d.E (J := I)).translateMap g
      (sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val) * gradedPathRepresentation d a := by
  let J : G × I → G × A := fun z => (z.1, a z.2)
  have hJ : Continuous J := continuous_fst.prodMk (a.continuous.comp continuous_snd)
  let D : G × A → (V →L[ℂ] V) := fun z =>
    (d.E.translateMap z.1 d.operator.val - d.operator.val) * d.representation z.2
  have hD : Continuous D := gradedPathExtend_defect_joint d
  let F : C(G × I, V →L[ℂ] V) := ⟨D ∘ J, hD.comp hJ⟩
  have he (g : G) : sectionOperator HM (F.curry g) =
      ((sectionEquivariantModule d.E (J := I)).translateMap g
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
          (sectionAdjointable HM (ContinuousMap.const I d.operator)).val) * gradedPathRepresentation d a := by
    apply ContinuousLinearMap.ext
    intro (x : U)
    apply ContinuousMap.ext
    intro t
    rfl
  exact ((sectionOperator HM (J := I)).continuous.comp F.curry.continuous).congr he

def gradedPathExtend : GradedKasparovCycle (κA.sectionGrading (J:=I)) (κB.sectionGrading (J:=I)) where
  E := sectionEquivariantModule d.E (J := I)
  countablyGenerated := section_countablyGenerated HM d.countablyGenerated
  grading := gradedPathGrade d
  grading_square x := ContinuousMap.ext fun t => d.grading_square (x t)
  grading_right x b := ContinuousMap.ext fun t => d.grading_right (x t) (b t)
  grading_inner x y := ContinuousMap.ext fun t => d.grading_inner (x t) (y t)
  grading_equivariant g x := ContinuousMap.ext fun t => d.grading_equivariant g (x t)
  representation := gradedPathRepresentation d
  representation_star := fun a x y => ContinuousMap.ext fun t => d.representation_star (a t) (x t) (y t)
  representation_bound := fun a => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t =>
      ((d.representation (a t)).le_of_opNorm_le (d.representation_bound (a t)) (x t)).trans
        (mul_le_mul (a.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg a))
  representation_grade a x := ContinuousMap.ext fun t => d.representation_grade (a t) (x t)
  representation_equivariant := fun g a => ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (d.representation_equivariant g (a t)) (x t)
  operator := sectionAdjointable HM (ContinuousMap.const I d.operator)
  operator_odd x := ContinuousMap.ext fun t => d.operator_odd (x t)
  compact_commutator := fun a => by
    let R := gradedPathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let R' := gradedPathRepFamily d ((κA.sectionGrading (J:=I)).grade a)
    let defect : C(I,V →L[ℂ] V) :=
      ⟨fun t => Q t*R t-R' t*Q t, (Q.continuous.mul R.continuous).sub (R'.continuous.mul Q.continuous)⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_commutator (a t))
  compact_square := fun a => by
    let R := gradedPathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let defect : C(I,V →L[ℂ] V) :=
      ⟨fun t => (Q t*Q t-1)*R t, ((Q.continuous.mul Q.continuous).sub continuous_const).mul R.continuous⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_square (a t))
  compact_adjoint := fun a => by
    change ((sectionAdjointable HM (ContinuousMap.const I d.operator)).val -
      (sectionModule HM (J := I)).adjointVal (sectionAdjointable HM (ContinuousMap.const I d.operator))) *
      gradedPathRepresentation d a ∈ _
    rw [gradedSectionAdjointStar]
    let R := gradedPathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let Q' := ContinuousMap.const I ((HM).adjointVal d.operator)
    let defect : C(I,V →L[ℂ] V) :=
      ⟨fun t => (Q t-Q' t)*R t, (Q.continuous.sub Q'.continuous).mul R.continuous⟩
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_adjoint (a t))
  compact_equivariance := fun g a => by
    let R := gradedPathRepFamily d a
    let Q := ContinuousMap.const I d.operator.val
    let Qg : C(I, V →L[ℂ] V) :=
      ⟨fun t => d.E.translateMap g (Q t), (d.E.translateMap g).continuous.comp Q.continuous⟩
    let defect : C(I,V →L[ℂ] V) :=
      ⟨fun t => (Qg t-Q t)*R t, (Qg.continuous.sub Q.continuous).mul R.continuous⟩
    have he : (sectionEquivariantModule d.E (J := I)).translateMap g
        (sectionAdjointable HM (ContinuousMap.const I d.operator)).val = sectionOperator HM Qg :=
      ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
    change ((sectionEquivariantModule d.E (J := I)).translateMap g
      (sectionAdjointable HM (ContinuousMap.const I d.operator)).val - sectionOperator HM Q) * sectionOperator HM R ∈ _
    rw [he]
    change sectionOperator HM defect ∈ _
    exact sectionOperator_mem_compact HM defect (fun t => d.compact_equivariance g (a t))

  continuous_domain := by
    let : α.StronglyContinuous := d.continuous_domain
    constructor
    intro a
    let F : C(G × I,A) := ⟨fun z => α z.1 (a z.2),
      α.continuous_uncurry.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
    exact F.curry.continuous
  continuous_codomain := by
    let : β.StronglyContinuous := d.continuous_codomain
    constructor
    intro b
    let F : C(G × I,B) := ⟨fun z => β z.1 (b z.2),
      β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
    exact F.curry.continuous
  continuous_module := by
    let : d.E.StronglyContinuous := d.continuous_module
    constructor
    intro x
    let F : C(G × I,V) := ⟨fun z => d.E.act z.1 (x z.2),
      d.E.continuous_act.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩
    exact F.curry.continuous
  continuous_equivariance_defect := continuous_gradedPathExtend_defect d

theorem gradedPathExtendSA (hd : star d.operator=d.operator) :
    @star _ (sectionAdjointableStarRing (𝕜:=ℂ) (C:=C(I,B))
      (sectionModule HM (J:=I))).toStarMul.toInvolutiveStar.toStar
      (gradedPathExtend d).operator=(gradedPathExtend d).operator := by
  apply sectionAdjointable_eq_star (𝕜:=ℂ) (C:=C(I,B)) (sectionModule HM (J:=I))
  intro x y
  apply ContinuousMap.ext
  intro t
  have h := d.E.hilbert.isAdjoint_star d.operator
  rw [hd] at h
  exact h (x t) (y t)

def gradedPathExtendEvaluation (t : I) :
    GradedFiberEvaluation (gradedPathExtend d) t (gradedEvalPullback d t) where
  map := ContinuousMap.evalCLM ℂ (M := d.E.hilbert.V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x,rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end Bost.KK.Graded

module

public import Bost.KK.Graded.PathExtend
public import Bost.KK.Graded.GradingAction

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.Analytic.GradedKasparovCycle

open ContinuousLinearMap Bost.KK.Group Bost.KK.Graded Bost.Statement

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  (c : GradedKasparovCycle κA κB)

local notation "Md" => c.E.hilbert
local notation "K" => HilbertModule.compactOperators (Md)

local instance OperatorHomotopy_vectorNorm : NormedAddCommGroup ((Md).V) := (Md).normedGroup
local instance OperatorHomotopy_vectorSpace : NormedSpace ℂ ((Md).V) := (Md).normedSpace
local instance OperatorHomotopy_operatorNorm : NormedRing (((Md).V) →L[ℂ] ((Md).V)) :=
  ContinuousLinearMap.toNormedRing
local instance OperatorHomotopy_operatorSub : ContinuousSub (((Md).V) →L[ℂ] ((Md).V)) :=
  IsTopologicalAddGroup.to_continuousSub

variable [Fact (IsCStar ℂ B)]

def gradedSectionRepresentation : A →ₙₐ[ℂ] (C(I,(Md).V) →L[ℂ] C(I,(Md).V)) where
  toFun a := sectionOperator (Md) (ContinuousMap.const I (c.representation a))
  map_zero' := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => by
    change c.representation 0 (x t)=0
    rw [map_zero,zero_apply]
  map_add' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_add c.representation a b) (x t)
  map_mul' a b := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_mul c.representation a b) (x t)
  map_smul' r a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_smul c.representation r a) (x t)

variable (S : C(I,HilbertModule.adjointable c.E.hilbert)) (hS : ∀ t, c.GradedAdmissibleOperator (S t))

def gradedPathRaw : C(I,(Md).V →L[ℂ] (Md).V) :=
  ⟨fun t => (S t).val,continuous_subtype_val.comp S.continuous⟩

def gradedPathAdjointRaw : C(I,(Md).V →L[ℂ] (Md).V) :=
  ⟨fun t => (star (S t)).val,continuous_subtype_val.comp (continuous_star.comp S.continuous)⟩

def gradedOperatorPathCycle
    (hC : ∀ a, Continuous fun z : G × I => (c.E.translateMap z.1 (S z.2).val-(S z.2).val)*c.representation a) :
    GradedKasparovCycle κA (κB.sectionGrading (J:=I)) where
  E := sectionEquivariantModule c.E (J:=I)
  countablyGenerated := section_countablyGenerated (Md) c.countablyGenerated
  grading := gradedPathGrade c
  grading_square x := ContinuousMap.ext fun t => c.grading_square (x t)
  grading_right x b := ContinuousMap.ext fun t => c.grading_right (x t) (b t)
  grading_inner x y := ContinuousMap.ext fun t => c.grading_inner (x t) (y t)
  grading_equivariant g x := ContinuousMap.ext fun t => c.grading_equivariant g (x t)
  representation := c.gradedSectionRepresentation
  representation_star a x y := ContinuousMap.ext fun t => c.representation_star a (x t) (y t)
  representation_bound a := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr fun t =>
      ((c.representation a).le_of_opNorm_le (c.representation_bound a) (x t)).trans
        (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg a))
  representation_grade a x := ContinuousMap.ext fun t => c.representation_grade a (x t)
  representation_equivariant g a := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_equivariant g a) (x t)
  operator := sectionAdjointable (Md) S
  operator_odd x := ContinuousMap.ext fun t => (hS t).1 (x t)
  compact_commutator a := by
    let R := ContinuousMap.const I (c.representation a)
    let R' := ContinuousMap.const I (c.representation (κA.grade a))
    let Q := gradedPathRaw c S
    let defect : C(I,(Md).V →L[ℂ] (Md).V) :=
      ⟨fun t => Q t*R t-R' t*Q t, (Q.continuous.mul R.continuous).sub (R'.continuous.mul Q.continuous)⟩
    change sectionOperator (Md) defect ∈ _
    exact sectionOperator_mem_compact (Md) defect (fun t => (hS t).2.1 a)
  compact_square a := by
    let R := ContinuousMap.const I (c.representation a)
    let Q := gradedPathRaw c S
    let defect : C(I,(Md).V →L[ℂ] (Md).V) :=
      ⟨fun t => (Q t*Q t-1)*R t, ((Q.continuous.mul Q.continuous).sub continuous_const).mul R.continuous⟩
    change sectionOperator (Md) defect ∈ _
    exact sectionOperator_mem_compact (Md) defect (fun t => (hS t).2.2.1 a)
  compact_adjoint a := by
    change ((sectionAdjointable (Md) S).val-(sectionModule (Md) (J:=I)).adjointVal (sectionAdjointable (Md) S))*
      c.gradedSectionRepresentation a ∈ _
    rw [gradedSectionAdjointStar c]
    let R := ContinuousMap.const I (c.representation a)
    let Q := gradedPathRaw c S
    let Q' := gradedPathAdjointRaw c S
    let defect : C(I,(Md).V →L[ℂ] (Md).V) :=
      ⟨fun t => (Q t-Q' t)*R t, (Q.continuous.sub Q'.continuous).mul R.continuous⟩
    change sectionOperator (Md) defect ∈ _
    exact sectionOperator_mem_compact (Md) defect (fun t => (hS t).2.2.2.1 a)
  compact_equivariance g a := by
    let R := ContinuousMap.const I (c.representation a)
    let Q := gradedPathRaw c S
    let Qg : C(I,(Md).V →L[ℂ] (Md).V) :=
      ⟨fun t => c.E.translateMap g (Q t),(c.E.translateMap g).continuous.comp Q.continuous⟩
    let defect : C(I,(Md).V →L[ℂ] (Md).V) :=
      ⟨fun t => (Qg t-Q t)*R t, (Qg.continuous.sub Q.continuous).mul R.continuous⟩
    have he : (sectionEquivariantModule c.E (J:=I)).translateMap g (sectionAdjointable (Md) S).val=
        sectionOperator (Md) Qg := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl
    change ((sectionEquivariantModule c.E (J:=I)).translateMap g (sectionAdjointable (Md) S).val-
      sectionOperator (Md) Q)*sectionOperator (Md) R ∈ _
    rw [he]
    change sectionOperator (Md) defect ∈ _
    exact sectionOperator_mem_compact (Md) defect (fun t => (hS t).2.2.2.2 g a)
  continuous_domain := c.continuous_domain
  continuous_codomain := (gradedPathExtend c).continuous_codomain
  continuous_module := (gradedPathExtend c).continuous_module
  continuous_equivariance_defect a := by
    let F : C(G × I,(Md).V →L[ℂ] (Md).V) := ⟨fun z =>
      (c.E.translateMap z.1 (S z.2).val-(S z.2).val)*c.representation a,hC a⟩
    have h := (sectionOperator (Md) (J:=I)).continuous.comp F.curry.continuous
    refine h.congr fun g => ?_
    exact ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t => rfl

omit [Fact (IsCStar ℂ B)] in
theorem gradedPathDefect_slice
    (hC : ∀ a, Continuous fun z : G × I => (c.E.translateMap z.1 (S z.2).val-(S z.2).val)*c.representation a)
    (t : I) (a : A) :
    Continuous fun g : G => (c.E.translateMap g (S t).val-(S t).val)*c.representation a :=
  ((hC a).comp (Continuous.prodMk_left t) :)

def gradedOperatorPathEvaluation
    (hC : ∀ a, Continuous fun z : G × I => (c.E.translateMap z.1 (S z.2).val-(S z.2).val)*c.representation a)
    (t : I) :
    GradedFiberEvaluation (c.gradedOperatorPathCycle S hS hC) t
      (c.gradedWithOperator (S t) (hS t) (c.gradedPathDefect_slice S hC t)) where
  map := ContinuousMap.evalCLM ℂ (M := (Md).V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x,rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end Bost.Analytic.GradedKasparovCycle

module

public import Bost.Almost.GradedExteriorEmbedding
public import Bost.KK.Graded.TensorRepresentation
public import Bost.KK.External.ExteriorCycle
public import Bost.KK.External.LinkingOperator
public import Bost.KK.External.TensorCompact
public import Bost.KK.External.TensorDense
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.GradedExterior.Embedded

open TensorModel

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  (c : GradedKasparovCycle.{u} κA κB)
  {L₀ : Type u} [NonUnitalCStarAlgebra L₀]
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding (E := c.E) e δ)
  {γ : IsometricAction ℂ GradingGroup L₀} [γ.PreservesStar]
  (gr : EquivariantEmbedding (E := c.moduleGrading.groupModule) e γ)


local instance : TopologicalSpace GradingGroup := ⊥
local instance exteriorCycleOrder1 : PartialOrder (MinimalTensor B N) := CStarAlgebra.spectralOrder _
local instance exteriorCycleStarOrder1 : StarOrderedRing (MinimalTensor B N) := CStarAlgebra.spectralOrderedRing _

def repAdjHom : A →⋆ₙₐ[ℂ] (c.E.hilbert).adjointable where
  toNonUnitalAlgHom := c.correspondence.correspondenceAdjRep
  map_star' a := (c.correspondence.repAdj_star a).symm

abbrev exteriorRep : MinimalTensor A N →ₙₐ[ℂ] (((hilb e)).V →L[ℂ] ((hilb e)).V) :=
  representation o (repAdjHom c)

def exteriorRepCLM : MinimalTensor A N →L[ℂ] (((hilb e)).V →L[ℂ] ((hilb e)).V) :=
  let F := exteriorRep c o (N := N)
  let linear : MinimalTensor A N →ₗ[ℂ] (((hilb e)).V →L[ℂ] ((hilb e)).V) :=
    { toFun := F
      map_add' := F.map_add'
      map_smul' := F.map_smul' }
  linear.mkContinuous 1 fun a => by
    change ‖repOp o (repAdjHom c) a‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact norm_repOp o (repAdjHom c) a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
@[simp] theorem exteriorRep_elementary (a : A) (n : N) :
    (exteriorRep c o (N := N)) (minimalElementary a n) = ((amp o) ((repAdjHom c) a) * (lmul e) n).val :=
  representation_elementary o (repAdjHom c) a n

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
@[simp] theorem exteriorRepCLM_apply (a : MinimalTensor A N) : (exteriorRepCLM c o (N := N)) a = (exteriorRep c o (N := N)) a := rfl

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_star (a : MinimalTensor A N) :
    ((hilb e)).IsAdjoint ((exteriorRep c o (N := N)) a) ((exteriorRep c o (N := N)) (star a)) :=
  repOp_adjoint o (repAdjHom c) a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_bound (a : MinimalTensor A N) : ‖(exteriorRep c o (N := N)) a‖ ≤ ‖a‖ :=
  norm_repOp o (repAdjHom c) a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_tmul (a : A) (d n : N) (v : (c.E.hilbert).V) :
    (exteriorRep c o (N := N)) (minimalElementary a d) (tmul e v n) =
      tmul e (c.representation a v) (d*n) := by
  let S := (amp o) ((repAdjHom c) a)
  have h₁ : (exteriorRep c o (N := N)) (minimalElementary a d) (tmul e v n) =
      S.val (((lmul e) d).val (tmul e v n)) :=
    DFunLike.congr_fun (exteriorRep_elementary c o a d) (tmul e v n)
  have h₂ : S.val (((lmul e) d).val (tmul e v n)) = S.val (tmul e v (d*n)) :=
    congrArg S.val (lmul_tmul e d v n)
  have h₃ : S.val (tmul e v (d*n)) = tmul e (c.representation a v) (d*n) :=
    amp_tmul o ((repAdjHom c) a) v (d*n)
  exact h₁.trans (h₂.trans h₃)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem exterior_translateMap_amp (g : G) (S : (c.E.hilbert).adjointable) :
    ((equivariantModule ν equiv)).translateMap g ((amp o) S).val = ((amp o) (c.E.translate g S)).val :=
  ext_tmul e fun v n => by
    change act ν equiv g (ampOp o S (act ν equiv g⁻¹ (tmul e v n))) = ampOp o (c.E.translate g S) (tmul e v n)
    rw [act_tmul,ampOp_tmul,act_tmul,ampOp_tmul,
      EquivariantHilbertModule.translate_val,EquivariantHilbertModule.translateMap_apply,
      ← ν.mul_apply,mul_inv_cancel,ν.one_apply]

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactAdjoint (a : MinimalTensor A N) :
    (((amp o) c.operator).val - (star ((amp o) c.operator)).val) * (exteriorRep c o (N := N)) a ∈ ((hilb e)).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ (((amp o) c.operator).val - (star ((amp o) c.operator)).val)).comp
    ((exteriorRepCLM c o (N := N)))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ ((hilb e)).isClosed_compactOperators _ a
  intro b n
  change (((amp o) c.operator).val - (star ((amp o) c.operator)).val) * (exteriorRep c o (N := N)) (minimalElementary b n) ∈ _
  have hr := congrArg (fun S : ((hilb e)).V →L[ℂ] ((hilb e)).V => (((amp o) c.operator).val-(star ((amp o) c.operator)).val)*S)
    (exteriorRep_elementary c o b n)
  let R := (repAdjHom c) b
  let S : (c.E.hilbert).adjointable := (c.operator-star c.operator)*R
  have h := ampRing_defect ((amp o)).toRingHom c.operator (star c.operator) R ((lmul e) n)
  have hs : (amp o) (star c.operator) = star ((amp o) c.operator) := map_star (amp o) c.operator
  have ht := congrArg (fun x : ((hilb e)).adjointable => ((amp o) c.operator - x) * ((amp o) R * (lmul e) n)) hs
  have hk : ((amp o) S*(lmul e) n).val ∈ ((hilb e)).compactOperators := amp_mul_lmul_mem_compact o (c.compact_adjoint b) n
  exact (hr.trans (congrArg (fun U : ((hilb e)).adjointable => U.val) (ht.symm.trans h))).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem exteriorRep_compactEquivariance (g : G) (a : MinimalTensor A N) :
    (((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val) * (exteriorRep c o (N := N)) a ∈ ((hilb e)).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ (((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val)).comp
    ((exteriorRepCLM c o (N := N)))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ ((hilb e)).isClosed_compactOperators _ a
  intro b n
  change (((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val) * (exteriorRep c o (N := N)) (minimalElementary b n) ∈ _
  have hr := congrArg₂ (fun S U : ((hilb e)).V →L[ℂ] ((hilb e)).V => (S-((amp o) c.operator).val)*U)
    (exterior_translateMap_amp c o ν equiv g c.operator) (exteriorRep_elementary c o b n)
  let R := (repAdjHom c) b
  let S : (c.E.hilbert).adjointable := (c.E.translate g c.operator-c.operator)*R
  have h := congrArg (fun U : ((hilb e)).adjointable => U.val)
    (ampRing_defect ((amp o)).toRingHom (c.E.translate g c.operator) c.operator R ((lmul e) n))
  have hk : ((amp o) S*(lmul e) n).val ∈ ((hilb e)).compactOperators := amp_mul_lmul_mem_compact o (c.compact_equivariance g b) n
  exact (hr.trans h).symm ▸ hk

omit [ν.StronglyContinuous] in
omit [SeparableSpace B] [SeparableSpace N] in
theorem exteriorRep_equivariant (g : G) (a : MinimalTensor A N) :
    ((equivariantModule ν equiv)).translateMap g ((exteriorRep c o (N := N)) a) = (exteriorRep c o (N := N)) (minimalAction α ν g a) := by
  let F := (((equivariantModule ν equiv)).translateMap g).comp ((exteriorRepCLM c o (N := N))) -
    ((exteriorRepCLM c o (N := N))).comp ((minimalAction α ν).toContinuousLinearMap g)
  have hbot : IsClosed ((⊥ : Submodule ℂ (((hilb e)).V →L[ℂ] ((hilb e)).V)) : Set (((hilb e)).V →L[ℂ] ((hilb e)).V)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set (((hilb e)).V →L[ℂ] ((hilb e)).V)))
  have he (b : A) (n : N) : F (minimalElementary b n) ∈ (⊥ : Submodule ℂ (((hilb e)).V →L[ℂ] ((hilb e)).V)) := by
    change ((equivariantModule ν equiv)).translateMap g ((exteriorRep c o (N := N)) (minimalElementary b n)) -
      (exteriorRep c o (N := N)) (minimalAction α ν g (minimalElementary b n)) = 0
    apply sub_eq_zero.mpr
    rw [minimalAction_elementary]
    apply ext_tmul e
    intro v m
    change act ν equiv g ((exteriorRep c o (N := N)) (minimalElementary b n)
      (act ν equiv g⁻¹ (tmul e v m))) = _
    rw [act_tmul, exteriorRep_tmul, act_tmul, exteriorRep_tmul, map_mul,
      ← ν.mul_apply, mul_inv_cancel, ν.one_apply]
    have h := DFunLike.congr_fun (c.representation_equivariant g b) v
    rw [EquivariantHilbertModule.translateMap_apply] at h
    rw [h]
  exact sub_eq_zero.mp (ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hbot he a)

def exteriorDefect (g : G) : MinimalTensor A N →L[ℂ] (((hilb e)).V →L[ℂ] ((hilb e)).V) :=
  (ContinuousLinearMap.mul ℂ _ (((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val)).comp
    ((exteriorRepCLM c o (N := N)))

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] in
omit [ν.StronglyContinuous] in
theorem norm_exteriorDefect (g : G) : ‖(exteriorDefect c o ν equiv) g‖ ≤ 2 * ‖((amp o) c.operator).val‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖(((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val) * (exteriorRep c o (N := N)) a‖ ≤ _
  have hT : ‖((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val‖ ≤ 2 * ‖((amp o) c.operator).val‖ := by
    calc _ ≤ ‖((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val‖ + ‖((amp o) c.operator).val‖ := norm_sub_le _ _
         _ ≤ ‖((amp o) c.operator).val‖ + ‖((amp o) c.operator).val‖ :=
           by gcongr; exact ((equivariantModule ν equiv)).norm_translateMap_apply_le g ((amp o) c.operator).val
         _ = _ := (two_mul _).symm
  exact (norm_mul_le _ _).trans (mul_le_mul hT ((exteriorRep_bound c o (N := N)) a) (norm_nonneg _) (by positivity))

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem continuous_exteriorDefect_elementary (a : A) (n : N) :
    Continuous fun g : G => (exteriorDefect c o ν equiv) g (minimalElementary a n) := by
  have hc : Continuous fun g : G => ((c.E.translate g c.operator - c.operator) * (repAdjHom c) a : (c.E.hilbert).adjointable) :=
    continuous_induced_rng.2 (c.continuous_equivariance_defect a)
  have he := (((ampCLM o).continuous.comp hc).mul (continuous_const (y := ((lmul e) n).val)))
  refine he.congr fun g => ?_
  change ((amp o) ((c.E.translate g c.operator - c.operator) * (repAdjHom c) a)).val * ((lmul e) n).val =
    (((equivariantModule ν equiv)).translateMap g ((amp o) c.operator).val - ((amp o) c.operator).val) * (exteriorRep c o (N := N)) (minimalElementary a n)
  have hm := exterior_translateMap_amp c o ν equiv g c.operator
  have hR := exteriorRep_elementary c o (N := N) a n
  have hC := congrArg₂ (fun x y : ((hilb e)).V →L[ℂ] ((hilb e)).V => (x - ((amp o) c.operator).val) * y) hm hR
  exact (congrArg Subtype.val (ampRing_defect ((amp o)).toRingHom (c.E.translate g c.operator) c.operator
    ((repAdjHom c) a) ((lmul e) n)).symm).trans hC.symm

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem continuous_exteriorDefect (a : MinimalTensor A N) :
    Continuous fun g : G => (exteriorDefect c o ν equiv) g a := by
  have hc : ∀ x ∈ Set.range (fun p : A × N => minimalElementary p.1 p.2),
      Continuous fun g : G => (exteriorDefect c o ν equiv) g x := by
    rintro _ ⟨⟨b,n⟩,rfl⟩
    exact (continuous_exteriorDefect_elementary c o ν equiv) b n
  exact ContinuousKasparovCycle.continuous_of_dense_bounded_span ((exteriorDefect c o ν equiv)) _ (by positivity)
    ((norm_exteriorDefect c o ν equiv)) dense_minimalElementary hc a


private theorem ampRing_twisted_comm {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (x y z : R) (a : S) (ha : a * f x = f x * a) :
    f x * (f y * a) - (f z * a) * f x = f (x*y-z*x) * a := by
  rw [mul_assoc (f z),ha,← mul_assoc (f z),← mul_assoc (f x),← sub_mul,
    ← map_mul,← map_mul,← map_sub]

private def coefficientGradeCLM : MinimalTensor A N →L[ℂ] MinimalTensor A N :=
  let F := leftTensorGrade (N := N) (κ := κA)
  let linear : MinimalTensor A N →ₗ[ℂ] MinimalTensor A N :=
    { toFun := F
      map_add' := F.toNonUnitalAlgHom.map_add'
      map_smul' := F.toNonUnitalAlgHom.map_smul' }
  linear.mkContinuous 1 (fun a => (NonUnitalStarAlgHom.norm_apply_le F a).trans_eq (one_mul _).symm)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactSquare (a : MinimalTensor A N) :
    (((amp o) c.operator).val * ((amp o) c.operator).val - 1) * (exteriorRep c o (N := N)) a ∈
      ((hilb e)).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ (((amp o) c.operator).val * ((amp o) c.operator).val - 1)).comp
    (exteriorRepCLM c o (N := N))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ ((hilb e)).isClosed_compactOperators _ a
  intro b n
  change (((amp o) c.operator).val * ((amp o) c.operator).val - 1) * (exteriorRep c o (N := N)) (minimalElementary b n) ∈ _
  have hr := congrArg (fun S : ((hilb e)).V →L[ℂ] ((hilb e)).V => (((amp o) c.operator).val*((amp o) c.operator).val-1)*S)
    (exteriorRep_elementary c o b n)
  let R := (repAdjHom c) b
  let S : (c.E.hilbert).adjointable := (c.operator*c.operator-1)*R
  have h := congrArg (fun U : ((hilb e)).adjointable => U.val) (ampRing_square ((amp o)).toRingHom c.operator R ((lmul e) n))
  have hk : ((amp o) S*(lmul e) n).val ∈ ((hilb e)).compactOperators := amp_mul_lmul_mem_compact o (c.compact_square b) n
  exact (hr.trans h).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactComm (a : MinimalTensor A N) :
    ((amp o) c.operator).val * (exteriorRep c o (N := N)) a -
      (exteriorRep c o (N := N)) (leftTensorGrade (N := N) (κ := κA) a) * ((amp o) c.operator).val ∈
      ((hilb e)).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ ((amp o) c.operator).val).comp (exteriorRepCLM c o (N := N)) -
    ((ContinuousLinearMap.mul ℂ _).flip ((amp o) c.operator).val).comp
      ((exteriorRepCLM c o (N := N)).comp (coefficientGradeCLM (κA := κA) (N := N)))
  change F a ∈ _
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ ((hilb e)).isClosed_compactOperators _ a
  intro b n
  change ((amp o) c.operator).val * (exteriorRep c o (N := N)) (minimalElementary b n) -
    (exteriorRep c o (N := N)) (leftTensorGrade (N := N) (κ := κA) (minimalElementary b n)) *
      ((amp o) c.operator).val ∈ _
  have hGrade := congrArg (exteriorRep c o (N := N)) (leftTensorGrade_elementary (κ := κA) b n)
  have hR := congrArg₂ (fun S U : ((hilb e)).V →L[ℂ] ((hilb e)).V => ((amp o) c.operator).val*S-U*((amp o) c.operator).val)
    (exteriorRep_elementary c o b n) (hGrade.trans (exteriorRep_elementary c o (κA.grade b) n))
  have hcomm : (lmul e) n * (amp o) c.operator = (amp o) c.operator * (lmul e) n :=
    Subtype.ext (amp_lmul_comm o c.operator n).symm
  have h := congrArg (fun U : ((hilb e)).adjointable => U.val) (ampRing_twisted_comm ((amp o)).toRingHom c.operator
    ((repAdjHom c) b) ((repAdjHom c) (κA.grade b)) ((lmul e) n) hcomm)
  let S : (c.E.hilbert).adjointable := c.operator*((repAdjHom c) b)-((repAdjHom c) (κA.grade b))*c.operator
  have hk : ((amp o) S*(lmul e) n).val ∈ ((hilb e)).compactOperators := amp_mul_lmul_mem_compact o (c.compact_commutator b) n
  exact (hR.trans h).symm ▸ hk


omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_grade (a : MinimalTensor A N) (x : ((hilb e)).V) :
    ((vectorGradingOn c.moduleGrading gr)) ((exteriorRep c o (N := N)) a x) =
      (exteriorRep c o (N := N)) (leftTensorGrade (N := N) (κ := κA) a) (((vectorGradingOn c.moduleGrading gr)) x) := by
  let U : ((hilb e)).V →L[ℂ] ((hilb e)).V := ((vectorGradingOn c.moduleGrading gr)).toContinuousLinearMap
  let F := (ContinuousLinearMap.mul ℂ _ U).comp (exteriorRepCLM c o (N := N)) -
    ((ContinuousLinearMap.mul ℂ _).flip U).comp
      ((exteriorRepCLM c o (N := N)).comp (coefficientGradeCLM (κA := κA) (N := N)))
  have he (b : A) (n : N) : F (minimalElementary b n) = 0 := by
    change U * exteriorRep c o (minimalElementary b n) -
      exteriorRep c o (leftTensorGrade (N := N) (κ := κA) (minimalElementary b n)) * U = 0
    apply sub_eq_zero.mpr
    rw [leftTensorGrade_elementary]
    apply ext_tmul e
    intro v k
    change (vectorGradingOn c.moduleGrading gr) (exteriorRep c o (minimalElementary b n) (tmul e v k)) =
      exteriorRep c o (minimalElementary (κA.grade b) n) ((vectorGradingOn c.moduleGrading gr) (tmul e v k))
    rw [exteriorRep_tmul,vectorGradingOn_tmul c.moduleGrading gr,vectorGradingOn_tmul c.moduleGrading gr,exteriorRep_tmul,
      show c.moduleGrading.grading (c.representation b v) = c.representation (κA.grade b) (c.moduleGrading.grading v)
        from c.representation_grade b v]
  have hbot : IsClosed ((⊥ : Submodule ℂ (((hilb e)).V →L[ℂ] ((hilb e)).V)) : Set (((hilb e)).V →L[ℂ] ((hilb e)).V)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set (((hilb e)).V →L[ℂ] ((hilb e)).V)))
  have hz : F a ∈ (⊥ : Submodule ℂ (((hilb e)).V →L[ℂ] ((hilb e)).V)) :=
    ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hbot he a
  exact DFunLike.congr_fun (sub_eq_zero.mp hz) x

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorOperator_odd (x : ((hilb e)).V) :
    (vectorGradingOn c.moduleGrading gr) (((amp o) c.operator).val x) = -((amp o) c.operator).val ((vectorGradingOn c.moduleGrading gr) x) := by
  let U : ((hilb e)).V →L[ℂ] ((hilb e)).V := ((vectorGradingOn c.moduleGrading gr)).toContinuousLinearMap
  have h : U.comp ((amp o) c.operator).val = - (((amp o) c.operator).val.comp U) :=
    ext_tmul e fun v n => by
      change (vectorGradingOn c.moduleGrading gr) (((amp o) c.operator).val (tmul e v n)) = -(((amp o) c.operator).val ((vectorGradingOn c.moduleGrading gr) (tmul e v n)))
      rw [amp_tmul,vectorGradingOn_tmul c.moduleGrading gr,vectorGradingOn_tmul c.moduleGrading gr,amp_tmul,
        show c.moduleGrading.grading (c.operator.val v) = -(c.operator.val (c.moduleGrading.grading v))
          from c.operator_odd v]
      exact map_neg (tmulLinear e) _ |> fun h => congrArg (fun f : N →ₗ[ℂ] ((hilb e)).V => f n) h
  exact DFunLike.congr_fun h x

def exterior : GradedKasparovCycle (leftCoefficientGrading ν (κ := κA))
    (leftCoefficientGrading ν (κ := κB)) := by
  let : α.StronglyContinuous := c.continuous_domain
  let : β.StronglyContinuous := c.continuous_codomain
  let : c.E.StronglyContinuous := c.continuous_module
  exact
    { E := (equivariantModule ν equiv)
      countablyGenerated := by
        let := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
        let : SeparableSpace ((hilb e)).V := separable_vectors e
        exact ((hilb e)).countablyGenerated_of_separableSpace
      grading := (vectorGradingOn c.moduleGrading gr)
      grading_square := vectorGradingOn_square c.moduleGrading gr
      grading_right := vectorGradingOn_right c.moduleGrading gr
      grading_inner := vectorGradingOn_inner c.moduleGrading gr
      grading_equivariant := vectorGradingOn_equivariant ν c.moduleGrading gr equiv
      representation := exteriorRep c o (N := N)
      representation_star := exteriorRep_star c o (N := N)
      representation_bound := exteriorRep_bound c o (N := N)
      representation_grade := exteriorRep_grade c o gr (N := N)
      representation_equivariant := exteriorRep_equivariant c o ν equiv
      operator := (amp o) c.operator
      operator_odd := exteriorOperator_odd c o gr (N := N)
      compact_commutator := exteriorRep_compactComm c o (N := N)
      compact_square := exteriorRep_compactSquare c o (N := N)
      compact_adjoint := exteriorRep_compactAdjoint c o (N := N)
      compact_equivariance := exteriorRep_compactEquivariance c o ν equiv
      continuous_domain := continuous_minimalAction α ν
      continuous_codomain := continuous_minimalAction β ν
      continuous_module := inferInstance
      continuous_equivariance_defect := continuous_exteriorDefect c o ν equiv }

theorem exterior_operator_orbit
    (h : Continuous fun g : G => c.E.translate g c.operator) :
    Continuous fun g : G => (exterior c o ν equiv gr).E.translate g (exterior c o ν equiv gr).operator := by
  apply Continuous.subtype_mk
  exact (((ampCLM (o)).continuous.comp h).congr fun g =>
    (exterior_translateMap_amp c o ν equiv g c.operator).symm)

theorem exterior_operator_selfAdjoint (h : star c.operator = c.operator) :
    star (exterior c o ν equiv gr).operator = (exterior c o ν equiv gr).operator := by
  change star (((amp o)) c.operator) = ((amp o)) c.operator
  rw [← map_star,h]

end Bost.KK.External.GradedExterior.Embedded

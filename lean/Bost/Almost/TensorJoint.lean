module

public import Bost.Almost.TensorCompare

@[expose] public section

noncomputable section

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact Bost.KK.External

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe u w

variable {G : Type*} [Group G] [TopologicalSpace G] (L : ContinuousLength G)
  {N : Type u} [NonUnitalCStarAlgebra N] [TopologicalSpace.SeparableSpace N]
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local instance : PartialOrder N := CStarAlgebra.spectralOrder N
local instance : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N



variable (c : ContinuousKasparovCycle.{_, _, _, _, w} (trivialComplexAction G) (trivialComplexAction G))

local notation "X" => BanachCycle.tensorScalar ν (iota L c)
local notation "Y" => iota L (c.tensor ν)
local notation "D" => CoeffData.scalar N
local notation "E" => BanachCycle.E (iota L c)
local notation "M" => c.E.hilbert
local notation "P" => Scalar.hilb N c.E.hilbert

def hilbertModPair : (M).adjointable →L[ℂ] modPair E :=
  (hilbertOperator M).codRestrict (modPair E) fun T =>
    mem_modPair_of_isModuleOperator E (isModuleOperator_hilbertOperator M T)

def sourceAmpLine (a : N) : (M).adjointable →L[ℂ] (X).E.Operator :=
  ((D).tensorOpL E ((iota L c).tensor_hL D) ((iota L c).tensor_hR D)
    (mulR N a) (mulL N a)).comp (hilbertModPair L c)

def ampAdjCLM : (M).adjointable →L[ℂ] (P).adjointable :=
  (Scalar.amp N M).toLinearMap.mkContinuous 1 (fun T => by
    rw [one_mul]
    exact Scalar.norm_amp_le N M T)

def lmulAdjCLM : N →L[ℂ] (P).adjointable :=
  let f := Scalar.lmul N M
  let fₗ : N →ₗ[ℂ] (P).adjointable :=
    { toFun := f
      map_add' := f.toNonUnitalAlgHom.map_add'
      map_smul' := f.toNonUnitalAlgHom.map_smul' }
  fₗ.mkContinuous 1 fun a => by
    change ‖(f a).val‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact Scalar.norm_lmul_le N M a

omit [TopologicalSpace.SeparableSpace N] in
@[simp] theorem ampAdjCLM_apply (T : (M).adjointable) :
    ampAdjCLM (N := N) c T = Scalar.amp N M T := rfl

omit [TopologicalSpace.SeparableSpace N] in
@[simp] theorem lmulAdjCLM_apply (a : N) :
    lmulAdjCLM c a = Scalar.lmul N M a := rfl

def targetAmpLine (a : N) : (M).adjointable →L[ℂ] (Y).E.Operator :=
  (hilbertOperator P).comp (((ContinuousLinearMap.mul ℂ (P).adjointable).flip
    (Scalar.lmul N M a)).comp (ampAdjCLM (N := N) c))

@[simp] theorem targetAmpLine_apply (a : N) (T : (M).adjointable) :
    targetAmpLine L ν c a T = hilbertOperator P (Scalar.amp N M T * Scalar.lmul N M a) := rfl

omit [TopologicalSpace.SeparableSpace N] [ν.PreservesStar] in
@[simp] theorem sourceAmpLine_apply (a : N) (T : (M).adjointable) :
    sourceAmpLine L ν c a T = (D).tensorOp E ((iota L c).tensor_hL D) ((iota L c).tensor_hR D)
      ⟨hilbertOperator M T, mem_modPair_of_isModuleOperator E (isModuleOperator_hilbertOperator M T)⟩
      (mulR N a) (mulL N a) := rfl

def jointAmpLine (a : N) : (M).adjointable →L[ℂ] ((Y).E.Operator × (X).E.Operator) :=
  (targetAmpLine L ν c a).prod (sourceAmpLine L ν c a)

theorem jointAmp_rank (v w : (M).V) (a b : N) :
    jointAmpLine L ν c (a*b) ((M).adjointableRankOne v w) =
      jointRankOne (compareCycleMap L ν c)
        ((D).sideTm (E).right v a, (D).sideTm (E).left (Conj.toConj w) b) := by
  apply Prod.ext
  · change targetAmpLine L ν c (a*b) ((M).adjointableRankOne v w) = _
    rw [targetAmpLine_apply]
    have he : Scalar.amp N M ((M).adjointableRankOne v w) * Scalar.lmul N M (a*b) =
        (P).adjointableRankOne (c.tensorTmul ν v a) (c.tensorTmul ν w (star b)) :=
      Subtype.ext (by rw [show a*b = a*star (star b) by rw [star_star]]
                      exact (Scalar.rankOne_tmul N M v w a (star b)).symm)
    rw [he, hilbertOperator_rankOne]
    change _ = (Y).E.rankOne (compareRight L ν c ((D).sideTm (E).right v a))
      (compareLeft L ν c ((D).sideTm (E).left (Conj.toConj w) b))
    rw [compareLeft_tm, compareRight_tm, Conj.ofConj_toConj]
    rfl
  · change sourceAmpLine L ν c (a*b) ((M).adjointableRankOne v w) = _
    rw [sourceAmpLine_apply]
    have he := hilbertOperator_rankOne M v w
    rw [(D).tensorOp_eq_of_coe E _ _ _
      ⟨(E).rankOne v (Conj.toConj w), mem_modPair_of_isModuleOperator E ((E).rankOne_isModuleOperator _ _)⟩ he]
    exact (D).tensorOp_rankOne E _ _ v (Conj.toConj w) _ a b

omit [TopologicalSpace.SeparableSpace N] [ν.PreservesStar] in
theorem sourceAmp_continuous (T : (M).adjointable) :
    Continuous (fun a : N => sourceAmpLine L ν c a T) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖hilbertOperator M T‖₊) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  simp only [sourceAmpLine_apply, ← (D).tensorOp_sub_mul]
  exact (D).norm_tensorOp_mul_le E _ _ _ (a-b)

theorem jointAmp_continuous (T : (M).adjointable) :
    Continuous (fun a : N => jointAmpLine L ν c a T) := by
  change Continuous fun a => (targetAmpLine L ν c a T, sourceAmpLine L ν c a T)
  apply Continuous.prodMk
  · simp only [targetAmpLine_apply]
    exact (hilbertOperator P).continuous.comp
      (continuous_const.mul (lmulAdjCLM (N := N) c).continuous)
  · exact sourceAmp_continuous L ν c T

theorem jointAmp_rank_mem (v w : (M).V) (a : N) :
    jointAmpLine L ν c a ((M).adjointableRankOne v w) ∈ jointCompact (compareCycleMap L ν c) := by
  let S := {a : N | jointAmpLine L ν c a ((M).adjointableRankOne v w) ∈ jointCompact (compareCycleMap L ν c)}
  have hS : IsClosed S := (Submodule.isClosed_topologicalClosure _).preimage
    (jointAmp_continuous L ν c ((M).adjointableRankOne v w))
  have hmul (a b : N) : a*b ∈ S := by
    change jointAmpLine L ν c (a*b) _ ∈ jointCompact (compareCycleMap L ν c)
    rw [jointAmp_rank]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
  have hu := CStarAlgebra.increasingApproximateUnit N
  have := hu.toIsApproximateUnit.neBot
  exact hS.mem_of_tendsto (hu.tendsto_mul_left a) (Filter.Eventually.of_forall (hmul a))

theorem jointAmp_mem_compact (T : (M).adjointable) (hT : T.val ∈ (M).compactOperators) (a : N) :
    jointAmpLine L ν c a T ∈ jointCompact (compareCycleMap L ν c) := by
  let F := jointAmpLine L ν c a
  have hspan : (Submodule.span ℂ (Set.range fun p : (M).V × (M).V =>
      (M).adjointableRankOne p.1 p.2)) ≤ (jointCompact (compareCycleMap L ν c)).comap F.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨v,w⟩, rfl⟩
    exact jointAmp_rank_mem L ν c v w a
  have hc : IsClosed (F ⁻¹' (jointCompact (compareCycleMap L ν c) : Set _)) :=
    (Submodule.isClosed_topologicalClosure _).preimage F.continuous
  exact closure_minimal hspan hc (((M).mem_closure_adjointableRankOne T).mpr hT)

theorem compare_rep_one : repAdj c.toKasparovCycle 1 = c.tensorUnitRep := Subtype.ext rfl

theorem compare_rep_tensor (a : N) :
    repAdj (c.tensor ν).toKasparovCycle a = c.tensorRepAdj a := Subtype.ext rfl

theorem compare_tensorSrc_coe :
    ((iota L c).tensorSrc : (iota L c).E.Operator) = hilbertOperator M c.tensorUnitRep := by
  change (hilbertCovariance c L).sourceOperator (1 : ℂ) = _
  rw [hilbertCovariance_source, compare_rep_one]

omit [TopologicalSpace.SeparableSpace N] [ν.PreservesStar] in
theorem compare_source_comm (a : N) :
    composeOperator (X).op ((X).cov.sourceOperator a) -
      composeOperator ((X).cov.sourceOperator a) (X).op =
      sourceAmpLine L ν c a (c.operator * c.tensorUnitRep - c.tensorUnitRep * c.operator) := by
  let x := iota L c
  let hyp := tensorHyp_scalar N ν
  change composeOperator ((D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) x.tensorOpr
      (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) ((x.tensorCov D hyp).sourceOperator a) -
    composeOperator ((x.tensorCov D hyp).sourceOperator a) ((D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D)
      x.tensorOpr (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) = _
  rw [x.tensor_compose_src D hyp, x.tensor_src_compose D hyp, ← (D).tensorOp_sub, sourceAmpLine_apply]
  apply (D).tensorOp_eq_of_coe
  simp only [Submodule.coe_sub, modCompose_coe]
  rw [compare_tensorSrc_coe]
  change composeOperator (hilbertOperator M c.operator) (hilbertOperator M c.tensorUnitRep) -
    composeOperator (hilbertOperator M c.tensorUnitRep) (hilbertOperator M c.operator) = _
  rw [compose_hilbertOperator, compose_hilbertOperator, ← hilbertOperator_sub]

omit [TopologicalSpace.SeparableSpace N] [ν.PreservesStar] in
theorem compare_source_square (a : N) :
    composeOperator (composeOperator (X).op (X).op - operatorId (X).E) ((X).cov.sourceOperator a) =
      sourceAmpLine L ν c a ((c.operator*c.operator - 1)*c.tensorUnitRep) := by
  let x := iota L c
  let hyp := tensorHyp_scalar N ν
  change composeOperator (composeOperator ((D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) x.tensorOpr
      (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N))
      ((D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) x.tensorOpr
        (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) -
      operatorId ((D).tensorPair x.E (x.tensor_hL D) (x.tensor_hR D))) ((x.tensorCov D hyp).sourceOperator a) = _
  rw [(D).compose_tensorOp, ContinuousLinearMap.id_comp, ← (D).tensorOp_id, ← (D).tensorOp_sub,
    x.tensor_compose_src D hyp, sourceAmpLine_apply]
  apply (D).tensorOp_eq_of_coe
  simp only [modCompose_coe, Submodule.coe_sub, modId_coe]
  rw [compare_tensorSrc_coe]
  change composeOperator (composeOperator (hilbertOperator M c.operator) (hilbertOperator M c.operator)
    - operatorId (hilbertPair M)) (hilbertOperator M c.tensorUnitRep) = _
  let T : (M).adjointable := c.operator*c.operator
  have hT : composeOperator (hilbertOperator M c.operator) (hilbertOperator M c.operator) =
      hilbertOperator M T := compose_hilbertOperator M c.operator c.operator
  have hOp : composeOperator (hilbertOperator M c.operator) (hilbertOperator M c.operator) -
      operatorId (hilbertPair M) = hilbertOperator M (T-1) :=
    (congrArg₂ (fun U V : (hilbertPair M).Operator => U-V) hT (hilbertOperator_one M).symm).trans
      (hilbertOperator_sub M T 1).symm
  exact (congrArg (fun U : (hilbertPair M).Operator =>
    composeOperator U (hilbertOperator M c.tensorUnitRep)) hOp).trans
      (compose_hilbertOperator M (T-1) c.tensorUnitRep)

omit [TopologicalSpace.SeparableSpace N] [ν.PreservesStar] in
theorem compare_source_equiv (g : G) (a : N) :
    composeOperator ((X).cov.group.translate g (X).op - (X).op) ((X).cov.sourceOperator a) =
      sourceAmpLine L ν c a ((c.E.translate g c.operator - c.operator)*c.tensorUnitRep) := by
  let x := iota L c
  let hyp := tensorHyp_scalar N ν
  change composeOperator ((x.tensorCov D hyp).group.translate g
      ((D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) x.tensorOpr
      (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) -
      (D).tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) x.tensorOpr
      (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) ((x.tensorCov D hyp).sourceOperator a) = _
  rw [x.tensor_translate D hyp, ← (D).tensorOp_sub, x.tensor_compose_src D hyp, sourceAmpLine_apply]
  apply (D).tensorOp_eq_of_coe
  simp only [modCompose_coe, Submodule.coe_sub]
  rw [compare_tensorSrc_coe]
  change composeOperator ((hilbertCovariance c L).group.translate g (hilbertOperator M c.operator) -
    hilbertOperator M c.operator) (hilbertOperator M c.tensorUnitRep) = _
  rw [hilbertCovariance_translate, ← hilbertOperator_sub, compose_hilbertOperator]

theorem compare_target_source (a : N) :
    (Y).cov.sourceOperator a = hilbertOperator P (c.tensorRepAdj a) := by
  change (hilbertCovariance (c.tensor ν) L).sourceOperator a = _
  rw [hilbertCovariance_source, compare_rep_tensor]
  rfl

theorem compare_target_op :
    (Y).op = hilbertOperator P (Scalar.amp N M c.operator) := rfl

private theorem compose_targetAmp (a : N) (T : (M).adjointable) :
    composeOperator (hilbertOperator P (Scalar.amp N M T)) (hilbertOperator P (c.tensorRepAdj a)) =
      targetAmpLine L ν c a (T*c.tensorUnitRep) :=
  (compose_hilbertOperator P _ _).trans (congrArg (hilbertOperator P) (c.amp_mul_tensorRepAdj T a))

theorem compare_target_comm (a : N) :
    composeOperator (Y).op ((Y).cov.sourceOperator a) -
      composeOperator ((Y).cov.sourceOperator a) (Y).op =
      targetAmpLine L ν c a (c.operator*c.tensorUnitRep-c.tensorUnitRep*c.operator) := by
  rw [compare_target_source,compare_target_op]
  let A := Scalar.amp N M
  let U := Scalar.lmul N M a
  let T := c.operator
  let R := c.tensorUnitRep
  have hR : composeOperator (hilbertOperator P (c.tensorRepAdj a)) (hilbertOperator P (A T)) =
      hilbertOperator P (A (R*T)*U) :=
    (compose_hilbertOperator P _ _).trans (congrArg (hilbertOperator P) (c.tensorRepAdj_mul_amp T a))
  have hsub : A (T*R-R*T)*U = A (T*R)*U - A (R*T)*U :=
    (congrArg (· * U) (map_sub A (T*R) (R*T))).trans (sub_mul _ _ _)
  exact ((congrArg₂ (fun V W : (hilbertPair P).Operator => V-W)
    (compose_targetAmp L ν c a T) hR).trans
      (hilbertOperator_sub P (A (T*R)*U) (A (R*T)*U)).symm).trans
    (congrArg (hilbertOperator P) hsub.symm)

theorem compare_target_square (a : N) :
    composeOperator (composeOperator (Y).op (Y).op - operatorId (Y).E) ((Y).cov.sourceOperator a) =
      targetAmpLine L ν c a ((c.operator*c.operator-1)*c.tensorUnitRep) := by
  rw [compare_target_source, compare_target_op, compose_hilbertOperator, ← map_mul (Scalar.amp N M)]
  let A := Scalar.amp N M
  let T : (M).adjointable := c.operator*c.operator
  have hA : A (T-1) = A T-1 := (map_sub A T 1).trans (congrArg (A T - ·) (map_one A))
  have hP : hilbertOperator P (A T) - operatorId (hilbertPair P) = hilbertOperator P (A (T-1)) :=
    (congrArg (hilbertOperator P (A T) - ·) (hilbertOperator_one P)).symm.trans
      ((hilbertOperator_sub P (A T) 1).symm.trans (congrArg (hilbertOperator P) hA.symm))
  exact (congrArg (fun S : (hilbertPair P).Operator =>
    composeOperator S (hilbertOperator P (c.tensorRepAdj a))) hP).trans (compose_targetAmp L ν c a (T-1))

theorem compare_target_translate (g : G) :
    (Y).cov.group.translate g (Y).op =
      hilbertOperator P (Scalar.amp N M (c.E.translate g c.operator)) := by
  exact (hilbertCovariance_translate (c.tensor ν) L g (Scalar.amp N M c.operator)).trans
    (congrArg (hilbertOperator P) (Subtype.ext (c.tensor_translateMap_amp ν g c.operator)))

theorem compare_target_equiv (g : G) (a : N) :
    composeOperator ((Y).cov.group.translate g (Y).op - (Y).op) ((Y).cov.sourceOperator a) =
      targetAmpLine L ν c a ((c.E.translate g c.operator-c.operator)*c.tensorUnitRep) := by
  rw [compare_target_translate,compare_target_op,compare_target_source]
  let A := Scalar.amp N M
  let T := c.E.translate g c.operator
  have hP : hilbertOperator P (A T) - hilbertOperator P (A c.operator) =
      hilbertOperator P (A (T-c.operator)) :=
    (hilbertOperator_sub P (A T) (A c.operator)).symm.trans
      (congrArg (hilbertOperator P) (map_sub A T c.operator).symm)
  exact (congrArg (fun S : (hilbertPair P).Operator =>
    composeOperator S (hilbertOperator P (c.tensorRepAdj a))) hP).trans
    (compose_targetAmp L ν c a (T-c.operator))

theorem compare_joint : (compareCycleMap L ν c).JointCompact where
  commutator a := by
    rw [compare_target_comm, compare_source_comm]
    exact jointAmp_mem_compact L ν c _ (c.compact_commutator 1) a
  square a := by
    rw [compare_target_square, compare_source_square]
    exact jointAmp_mem_compact L ν c _ (c.compact_square 1) a
  localizedConjugate g a := by
    rw [compare_target_equiv, compare_source_equiv]
    exact jointAmp_mem_compact L ν c _ (c.compact_equivariance g 1) a

theorem iota_tensorScalar (c : ContinuousKasparovCycle.{_, _, _, _, w} (trivialComplexAction G) (trivialComplexAction G)) :
    ((iota L c).tensorScalar ν).toKK = (iota L (c.tensor ν)).toKK :=
  BanachCycle.toKK_eq_of_homotopy ((compareCycleMap L ν c).homotopy (compare_joint L ν c))

end Bost.Lafforgue

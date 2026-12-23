module

public import Bost.KK.Descent.Factorization.CycleAlgebraLift
public import Bost.LocallyCompact.HaarMappingCylinderAction

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "B" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleLiftActionCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleLiftActionRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleLiftActionRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def translateAdj (g : G) : D ≃+* D where
  toFun := c.E.translate g
  invFun := c.E.translate g⁻¹
  left_inv T := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    simp only [EquivariantHilbertModule.translate_val,EquivariantHilbertModule.translateMap_apply,
      inv_inv,← c.E.act_mul,inv_mul_cancel,c.E.act_one]
  right_inv T := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    simp only [EquivariantHilbertModule.translate_val,EquivariantHilbertModule.translateMap_apply,
      inv_inv,← c.E.act_mul,mul_inv_cancel,c.E.act_one]
  map_add' T S := Subtype.ext (map_add (c.E.translateMap g) T.val S.val)
  map_mul' T S := Subtype.ext (c.E.translateMap_mul g T.val S.val)

def translateAction : IsometricAction 𝕜 G ↥(c.E.hilbert.adjointable) where
  toMonoidHom :=
    { toFun := translateAdj c
      map_one' := RingEquiv.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun x => by
        change c.E.act 1 (T.val (c.E.act (1:G)⁻¹ x))=T.val x
        rw [inv_one,c.E.act_one,c.E.act_one])
      map_mul' g h := RingEquiv.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun x => by
        change c.E.act (g*h) (T.val (c.E.act (g*h)⁻¹ x))=
          c.E.act g (c.E.act h (T.val (c.E.act h⁻¹ (c.E.act g⁻¹ x))))
        rw [mul_inv_rev,c.E.act_mul,c.E.act_mul]) }
  norm_toMonoidHom g T := c.E.norm_translateMap_apply g T.val
  smul_toMonoidHom g r T := Subtype.ext (map_smul (c.E.translateMap g) r T.val)

theorem translateAction_apply (g : G) (T : D) : translateAction c g T = c.E.translate g T := rfl

instance : (translateAction c).PreservesStar where
  map_star g T := Subtype.ext ((c.E.translate_isAdjoint g ((M).isAdjoint_star T)).unique
    ((M).isAdjoint_star (c.E.translate g T)))

theorem translate_rep (g : G) (a : X.alg.carrier) : translateAction c g (repHom c a)=repHom c (X.alg.action g a) :=
  Subtype.ext (c.representation_equivariant g a)

theorem translate_evenProjection (g : G) : translateAction c g (evenProjection c)=evenProjection c := by
  change translateAction c g ((((1/2 : ℝ):𝕜)) • (1+c.grading)) = (((1/2 : ℝ):𝕜)) • (1+c.grading)
  rw [(translateAction c).map_smul,map_add,map_one]
  rw [translateAction_apply,c.grading_equivariant]

theorem translate_liftedProjection (g : G) (i : Fin 2) :
    translateAction c g (liftedProjection c i) = liftedProjection c i := by
  fin_cases i <;> simp [liftedProjection,translate_evenProjection]

def rightDefect (g : G) (a : X.alg.carrier) : D :=
  repHom c a*(translateAction c g c.operator-c.operator)

include hc in
theorem rightDefect_compact (g : G) (a : X.alg.carrier) : (rightDefect c g a).val ∈ (M).compactOperators := by
  have h : star (((translateAction c g c.operator-c.operator)*(repHom c (star a))) : D) = rightDefect c g a := by
    rw [star_mul,map_star,star_star,star_sub,← IsometricAction.PreservesStar.map_star,hc]
    rfl
  rw [← h]
  exact Uniqueness.star_val_mem_compact (M) (c.compact_equivariance g (star a))

include hc in
theorem rightDefect_continuous (a : X.alg.carrier) : Continuous fun g => rightDefect c g a := by
  have h : Continuous fun g => (translateAction c g c.operator-c.operator)*repHom c (star a) :=
    (c.continuous_equivariance_defect (star a)).subtype_mk _
  refine (continuous_star.comp h).congr fun g => ?_
  change star ((translateAction c g c.operator-c.operator)*repHom c (star a)) = rightDefect c g a
  rw [star_mul,map_star,star_star,star_sub,← IsometricAction.PreservesStar.map_star,hc]
  rfl

include hc in
theorem rightDefect_uncurry : Continuous fun z : G × X.alg.carrier => rightDefect c z.1 z.2 := by
  have hbound (g : G) : ‖translateAction c g c.operator-c.operator‖ ≤ 2*‖c.operator‖ := by
    exact (norm_sub_le _ _).trans_eq (by rw [(translateAction c).norm_apply,two_mul])
  let L (g : G) : X.alg.carrier →L[𝕜] D :=
    ((ContinuousLinearMap.mul 𝕜 ↥(c.E.hilbert.adjointable)).flip (translateAction c g c.operator-c.operator)).comp (repCLM c)
  have hL (g : G) : LipschitzWith ⟨2*‖c.operator‖,by positivity⟩ (L g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    change ‖repHom c (a-b)*(translateAction c g c.operator-c.operator)‖ ≤ (2*‖c.operator‖)*‖a-b‖
    exact (norm_mul_le _ _).trans ((mul_le_mul (c.representation_bound (a-b)) (hbound g) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact continuous_prod_of_dense_continuous_lipschitzWith' (fun z : G × X.alg.carrier => L z.1 z.2)
    ⟨2*‖c.operator‖,by positivity⟩ dense_univ hL (fun a _ => rightDefect_continuous c hc a)

theorem liftedEntry_defect (g : G) (i j : Fin 2) (a : X.alg.carrier) :
    translateAction c g (liftedEntry c i j a)-liftedEntry c i j (X.alg.action g a) =
      if i=j then 0 else liftedProjection c i * rightDefect c g (X.alg.action g a) := by
  let q : D := liftedProjection c i
  let r : D := repHom c (X.alg.action g a)
  let f := translateAction c g
  have hA : f (liftedEntry c i j a)=q*r*f (liftedSwitch c i j) := by
    rw [liftedEntry_apply,map_mul f,map_mul f,translate_liftedProjection,translate_rep]
  have hB : liftedEntry c i j (X.alg.action g a)=q*r*liftedSwitch c i j := liftedEntry_apply _ _ _ _
  rw [hA,hB]
  by_cases hij : i=j
  · have h : liftedSwitch c i j=1 := ite_eq_left hij
    rw [h,map_one,sub_self,ite_eq_left hij]
  · have h : liftedSwitch c i j=c.operator := ite_eq_right hij
    rw [h,ite_eq_right hij,← mul_sub]
    exact mul_assoc _ _ _

theorem liftMatrix_defect_eq (g : G) (a : B) :
    translateAction c g (liftMatrix c a)-liftMatrix c ((Matrix2.obj X).alg.action g a) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (if i=j then 0 else liftedProjection c i * rightDefect c g (X.alg.action g (Matrix2.entry X a i j))) := by
  rw [liftMatrix_apply,liftMatrix_apply]
  simp only [map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := Matrix2.entry_equivariant X a g i j
  change Matrix2.entry X ((Matrix2.obj X).alg.action g a) i j = _ at h
  rw [h]
  exact liftedEntry_defect c g i j _

include hc in
theorem liftMatrix_defect (g : G) (a : B) :
    (translateAction c g (liftMatrix c a)-liftMatrix c ((Matrix2.obj X).alg.action g a)).val ∈ (M).compactOperators := by
  rw [liftMatrix_defect_eq]
  let T (i j : Fin 2) : D :=
    if i=j then 0 else liftedProjection c i*rightDefect c g (X.alg.action g (Matrix2.entry X a i j))
  change (M).adjointable.val (∑ i : Fin 2, ∑ j : Fin 2, T i j) ∈ (M).compactOperators
  simp only [map_sum]
  apply (M).compactOperators.sum_mem
  intro i _
  apply (M).compactOperators.sum_mem
  intro j _
  change (T i j).val ∈ _
  unfold T
  by_cases hij : i=j
  · rw [ite_eq_left hij]; exact (M).compactOperators.zero_mem
  · rw [ite_eq_right hij]
    exact (M).adjointable_mul_mem_compact _ (rightDefect_compact c hc g _)

include hc in
theorem liftMatrix_orbit_continuous (a : B) : Continuous fun g => translateAction c g (liftMatrix c a) := by
  let : (Matrix2.obj X).alg.action.StronglyContinuous := (Matrix2.obj X).continuous
  have hdef : Continuous fun g => translateAction c g (liftMatrix c a)-liftMatrix c ((Matrix2.obj X).alg.action g a) := by
    suffices h : Continuous fun (g : G) => ∑ i : Fin 2, ∑ j : Fin 2,
      (if i=j then 0 else liftedProjection c i*rightDefect c g (X.alg.action g (Matrix2.entry X a i j))) from
      h.congr fun g => (liftMatrix_defect_eq c g a).symm
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases hij : i=j
    · simp only [hij]; exact continuous_const
    · simp only [hij]
      exact continuous_const.mul ((rightDefect_uncurry c hc).comp (continuous_id.prodMk
        (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) (Matrix2.entry X a i j))))
  exact (hdef.add ((liftMatrix c).continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit
    (α := (Matrix2.obj X).alg.action) a))).congr (fun _ => sub_add_cancel _ _)

end Bost.KK.Factorization

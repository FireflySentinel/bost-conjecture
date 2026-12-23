module

public import Bost.Almost.BanachTensor
public import Bost.Almost.ScalarInto
public import Bost.Lafforgue.Banach.Iota
public import Bost.Lafforgue.Banach.ConeCycle
public import Bost.KK.External.Cycle

@[expose] public section

noncomputable section

open scoped TensorProduct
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

def compareLeftBilin : Conj c.E.hilbert.V →L[ℂ] N →L[ℂ] Conj (c.tensor ν).E.hilbert.V :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun ξ n => Conj.toConj (c.tensorTmul ν (Conj.ofConj ξ) (star n)))
      (fun ξ η n => by rw [Conj.ofConj_add, map_add, _root_.add_apply, Conj.toConj_add])
      (fun a ξ n => by rw [Conj.ofConj_smul, map_smul, _root_.smul_apply, Conj.toConj_smul]; simp)
      (fun ξ n m => by rw [star_add, map_add, Conj.toConj_add])
      (fun a ξ n => by rw [star_smul, map_smul, Conj.toConj_smul]; simp))
    1 (fun ξ n => by
      change ‖Conj.toConj (c.tensorTmul ν (Conj.ofConj ξ) (star n))‖ ≤ 1 * ‖ξ‖ * ‖n‖
      rw [one_mul, Conj.norm_toConj]
      exact (c.norm_tensorTmul_le ν _ _).trans_eq (by rw [Conj.norm_ofConj, norm_star]))

@[simp] theorem compareLeftBilin_apply (ξ : Conj c.E.hilbert.V) (n : N) :
    compareLeftBilin ν c ξ n = Conj.toConj (c.tensorTmul ν (Conj.ofConj ξ) (star n)) := rfl

theorem norm_compareLeftBilin_le (ξ : Conj c.E.hilbert.V) (n : N) :
    ‖compareLeftBilin ν c ξ n‖ ≤ ‖ξ‖ * ‖n‖ := by
  rw [compareLeftBilin_apply, Conj.norm_toConj]
  exact (c.norm_tensorTmul_le ν _ _).trans_eq (by rw [Conj.norm_ofConj, norm_star])

def compareLeft : (X).E.Left →L[ℂ] (Y).E.Left :=
  scalarInto (hilbertLeft c.E.hilbert) (compareLeftBilin ν c) (norm_compareLeftBilin_le ν c)

def compareRight : (X).E.Right →L[ℂ] (Y).E.Right :=
  scalarInto c.E.hilbert.right (c.tensorTmul ν) (c.norm_tensorTmul_le ν)

@[simp] theorem compareLeft_tm (ξ : (iota L c).E.Left) (n : N) :
    compareLeft L ν c ((D).sideTm (iota L c).E.left ξ n) =
      Conj.toConj (c.tensorTmul ν (Conj.ofConj ξ) (star n)) :=
  scalarInto_tm _ _ _ _ _

@[simp] theorem compareRight_tm (v : (iota L c).E.Right) (n : N) :
    compareRight L ν c ((D).sideTm (iota L c).E.right v n) = c.tensorTmul ν v n :=
  scalarInto_tm _ _ _ _ _

theorem compare_pairing (ξ : (X).E.Left) (v : (X).E.Right) :
    (Y).E.pairing (compareLeft L ν c ξ) (compareRight L ν c v) = (X).E.pairing ξ v := by
  let P := (ContinuousLinearMap.compL ℂ (X).E.Right (Y).E.Right N).flip (compareRight L ν c)
  have he : P.comp ((Y).E.pairing.comp (compareLeft L ν c)) = (X).E.pairing := by
    apply (D).pair_ext (iota L c).E
    intro a m b n
    change (Y).E.pairing (compareLeft L ν c ((D).sideTm (iota L c).E.left a m))
      (compareRight L ν c ((D).sideTm (iota L c).E.right b n)) =
      (D).tensorPairing (iota L c).E ((D).sideTm (iota L c).E.left a m) ((D).sideTm (iota L c).E.right b n)
    rw [compareLeft_tm, compareRight_tm, CoeffData.tensorPairing_tm]
    change (c.tensor ν).E.hilbert.inner (c.tensorTmul ν (Conj.ofConj a) (star m))
      (c.tensorTmul ν b n) = c.E.hilbert.inner (Conj.ofConj a) b • (m*n)
    rw [c.tensor_inner_tmul ν, star_star]
  exact congrArg (fun F : (X).E.Left →L[ℂ] (X).E.Right →L[ℂ] N => F ξ v) he

def compareCycleMap : CycleMap X Y where
  left := compareLeft L ν c
  right := compareRight L ν c
  left_coeff a ξ := scalarInto_coeff (hilbertLeft c.E.hilbert) (compareLeftBilin ν c)
    (norm_compareLeftBilin_le ν c) (mulL N) ((iota L c).tensor_hL D) norm_mulL_le
    a (hilbertLeft (c.tensor ν).E.hilbert a) (fun v n => by
      rw [compareLeftBilin_apply, compareLeftBilin_apply, hilbertLeft_apply, Conj.ofConj_toConj,
        mulL_apply, star_mul, c.tensor_right_tmul]) ξ
  right_coeff a ξ := scalarInto_coeff c.E.hilbert.right (c.tensorTmul ν)
    (c.norm_tensorTmul_le ν) (mulR N) ((iota L c).tensor_hR D) norm_mulR_le
    a ((c.tensor ν).E.hilbert.right a) (fun v n => (c.tensor_right_tmul ν a v n).symm) ξ
  pairing := compare_pairing L ν c
  left_group g ξ := scalarInto_intertwine (hilbertLeft c.E.hilbert) (compareLeftBilin ν c)
    (norm_compareLeftBilin_le ν c)
    (CoeffData.actComm (iota L c).E.left (iota L c).cov.group.leftAction
      ((iota L c).tensor_hUL D (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) ((iota L (c.tensor ν)).cov.group.leftAction.action g).toContinuousLinearMap (fun v n => by
      change compareLeftBilin ν c (Conj.toConj (c.E.act g (Conj.ofConj v))) (ν g n) =
        Conj.toConj ((c.tensor ν).E.act g (Conj.ofConj (compareLeftBilin ν c v n)))
      rw [compareLeftBilin_apply, compareLeftBilin_apply, Conj.ofConj_toConj, Conj.ofConj_toConj,
        c.tensor_act_tmul, IsometricAction.PreservesStar.map_star]) ξ
  right_group g ξ := scalarInto_intertwine c.E.hilbert.right (c.tensorTmul ν) (c.norm_tensorTmul_le ν)
    (CoeffData.actComm (iota L c).E.right (iota L c).cov.group.rightAction
      ((iota L c).tensor_hUR D (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) ((iota L (c.tensor ν)).cov.group.rightAction.action g).toContinuousLinearMap
      (fun v n => (c.tensor_act_tmul ν g v n).symm) ξ
  left_source a ξ := scalarInto_intertwine (hilbertLeft c.E.hilbert) (compareLeftBilin ν c)
    (norm_compareLeftBilin_le ν c)
    (modLL (iota L c).E ((iota L c).tensorSrc)) (mulR N a) ((Y).cov.left a)
    (fun v n => by
      change compareLeftBilin ν c (Conj.toConj (c.representation (star 1) (Conj.ofConj v))) (n*a) =
        Conj.toConj ((c.tensor ν).representation (star a) (Conj.ofConj (compareLeftBilin ν c v n)))
      rw [compareLeftBilin_apply, compareLeftBilin_apply, Conj.ofConj_toConj, Conj.ofConj_toConj,
        star_one, star_mul, c.tensor_representation_tmul]) ξ
  right_source a ξ := scalarInto_intertwine c.E.hilbert.right (c.tensorTmul ν) (c.norm_tensorTmul_le ν)
    (modRL (iota L c).E ((iota L c).tensorSrc)) (mulL N a) ((Y).cov.right.representation a)
    (fun v n => (c.tensor_representation_tmul ν a v n).symm) ξ
  left_grading ξ := scalarInto_intertwine (hilbertLeft c.E.hilbert) (compareLeftBilin ν c)
    (norm_compareLeftBilin_le ν c)
    (modLL (iota L c).E ((iota L c).tensorGr)) (ContinuousLinearMap.id ℂ N) (Y).grading.1
    (fun v n => by
      change compareLeftBilin ν c (Conj.toConj ((star c.grading).val (Conj.ofConj v))) n =
        Conj.toConj ((star (c.tensor ν).grading).val (Conj.ofConj (compareLeftBilin ν c v n)))
      rw [c.grading_star, (c.tensor ν).grading_star, compareLeftBilin_apply, compareLeftBilin_apply,
        Conj.ofConj_toConj, Conj.ofConj_toConj, c.tensor_grading_tmul]) ξ
  right_grading ξ := scalarInto_intertwine c.E.hilbert.right (c.tensorTmul ν) (c.norm_tensorTmul_le ν)
    (modRL (iota L c).E ((iota L c).tensorGr)) (ContinuousLinearMap.id ℂ N) (Y).grading.2
    (fun v n => (c.tensor_grading_tmul ν v n).symm) ξ
  left_op ξ := scalarInto_intertwine (hilbertLeft c.E.hilbert) (compareLeftBilin ν c)
    (norm_compareLeftBilin_le ν c)
    (modLL (iota L c).E ((iota L c).tensorOpr)) (ContinuousLinearMap.id ℂ N) (Y).op.1
    (fun v n => by
      change compareLeftBilin ν c (Conj.toConj ((star c.operator).val (Conj.ofConj v))) n =
        Conj.toConj ((star (c.tensor ν).operator).val (Conj.ofConj (compareLeftBilin ν c v n)))
      rw [compareLeftBilin_apply, compareLeftBilin_apply, Conj.ofConj_toConj, Conj.ofConj_toConj,
        c.tensor_star_operator_tmul]) ξ
  right_op ξ := scalarInto_intertwine c.E.hilbert.right (c.tensorTmul ν) (c.norm_tensorTmul_le ν)
    (modRL (iota L c).E ((iota L c).tensorOpr)) (ContinuousLinearMap.id ℂ N) (Y).op.2
    (fun v n => (c.tensor_operator_tmul ν v n).symm) ξ

end Bost.Lafforgue

module

public import Bost.Lafforgue.Banach.TensorEval

@[expose] public section

noncomputable section

open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact Bost.Lafforgue

namespace Bost.Lafforgue



universe u w

abbrev trivialComplexAction (G : Type*) [Group G] : IsometricAction ℂ G ℂ := IsometricAction.trivial

instance (G : Type*) [Group G] : (trivialComplexAction G).PreservesStar :=
  ⟨fun _ _ => rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  {N : Type u} [NonUnitalCStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (ν : IsometricAction ℂ G N) [ν.StronglyContinuous]



abbrev BanachCycle.tensorScalar (x : BanachCycle.{w} (trivialComplexAction G) (trivialComplexAction G) L) : BanachCycle.{max w u} ν ν L :=
  x.tensorGen (CoeffData.scalar N) (tensorHyp_scalar N ν)

abbrev BanachCycle.tensorPath
    (z : BanachCycle.{w} (trivialComplexAction G) (sectionAction (J := I) (trivialComplexAction G)) L) :
    BanachCycle.{max w u} ν (sectionAction (J := I) ν) L :=
  z.tensorGen (CoeffData.path N) (tensorHyp_path N ν)

namespace BanachCycle.Evaluation

variable {z : BanachCycle.{w} (trivialComplexAction G) (sectionAction (J := I) (trivialComplexAction G)) L} {t : I}
  {x : BanachCycle.{w} (trivialComplexAction G) (trivialComplexAction G) L} (e : z.Evaluation t x)

local notation "D" => CoeffData.path N
local notation "D'" => CoeffData.scalar N

theorem left_annihilate (b : C(I, ℂ)) (v : z.E.Left) (hb : b t = 0) : e.left (z.E.left b v) = 0 := by
  rw [e.left_coeff b v, hb, map_zero, _root_.zero_apply]

theorem right_annihilate (b : C(I, ℂ)) (v : z.E.Right) (hb : b t = 0) : e.right (z.E.right b v) = 0 := by
  rw [e.right_coeff b v, hb, map_zero, _root_.zero_apply]

def tensorLeft : (D).Side z.E.left →L[ℂ] (D').Side x.E.left :=
  (D).sideTrans D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)

def tensorRight : (D).Side z.E.right →L[ℂ] (D').Side x.E.right :=
  (D).sideTrans D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem tensorLeft_tm (v : z.E.Left) (n : N) :
    e.tensorLeft (N := N) ((D).sideTm z.E.left v n) = (D').sideTm x.E.left (e.left v) n :=
  (D).sideTrans_tm D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb) v n

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem tensorRight_tm (v : z.E.Right) (n : N) :
    e.tensorRight (N := N) ((D).sideTm z.E.right v n) = (D').sideTm x.E.right (e.right v) n :=
  (D).sideTrans_tm D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb) v n

omit [PartialOrder N] [StarOrderedRing N] in
theorem tensorLeft_surjective : Function.Surjective (e.tensorLeft (N := N)) :=
  (D).sideTrans_surjective D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb) e.left_surjective
    (scalar_sideK_bot x.E.left)

omit [PartialOrder N] [StarOrderedRing N] in
theorem tensorRight_surjective : Function.Surjective (e.tensorRight (N := N)) :=
  (D).sideTrans_surjective D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb) e.right_surjective
    (scalar_sideK_bot x.E.right)

theorem tensorLeft_ker (ξ : (D).Side z.E.left) (hξ : e.tensorLeft (N := N) ξ = 0) :
    ξ ∈ (leftSpan (z.tensorPath ν).E {b | b t = 0}).topologicalClosure :=
  sideTrans_ker z.E.left x.E.left e.left t (fun _ b v hb => e.left_annihilate b v hb) (mulL N) (z.tensor_hL D) norm_mulL_le
    (cstar_approx_left N) e.left_surjective e.left_ker ξ hξ

theorem tensorRight_ker (ξ : (D).Side z.E.right) (hξ : e.tensorRight (N := N) ξ = 0) :
    ξ ∈ (rightSpan (z.tensorPath ν).E {b | b t = 0}).topologicalClosure :=
  sideTrans_ker z.E.right x.E.right e.right t (fun _ b v hb => e.right_annihilate b v hb) (mulR N) (z.tensor_hR D) norm_mulR_le
    (cstar_approx_right N) e.right_surjective e.right_ker ξ hξ

theorem tensorLeft_coeff (b : C(I, N)) (ξ : (D).Side z.E.left) :
    e.tensorLeft (N := N) ((z.tensorPath ν).E.left b ξ) = (x.tensorScalar ν).E.left (b t) (e.tensorLeft (N := N) ξ) := by
  have he := (D).sideTrans_sideAct D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)
    (mulL N) (z.tensor_hL D) (x.tensor_hL D') norm_mulL_le
    (ContinuousMap.evalCLM ℂ t) (fun φ : C(I, ℂ) => φ t) (fun φ m => rfl) e.left_coeff b
  exact congrArg (fun F : (D).Side z.E.left →L[ℂ] (D').Side x.E.left => F ξ) he

theorem tensorRight_coeff (b : C(I, N)) (v : (D).Side z.E.right) :
    e.tensorRight (N := N) ((z.tensorPath ν).E.right b v) = (x.tensorScalar ν).E.right (b t) (e.tensorRight (N := N) v) := by
  have he := (D).sideTrans_sideAct D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)
    (mulR N) (z.tensor_hR D) (x.tensor_hR D') norm_mulR_le
    (ContinuousMap.evalCLM ℂ t) (fun φ : C(I, ℂ) => φ t) (fun φ m => rfl) e.right_coeff b
  exact congrArg (fun F : (D).Side z.E.right →L[ℂ] (D').Side x.E.right => F v) he

theorem tensor_pairing (ξ : (D).Side z.E.left) (v : (D).Side z.E.right) :
    (x.tensorScalar ν).E.pairing (e.tensorLeft (N := N) ξ) (e.tensorRight (N := N) v) =
      (z.tensorPath ν).E.pairing ξ v t := by
  let P := (ContinuousLinearMap.compL ℂ ((D).Side z.E.right) ((D').Side x.E.right) N).flip (e.tensorRight (N := N))
  let Q := ContinuousLinearMap.compL ℂ ((D).Side z.E.right) C(I, N) N (ContinuousMap.evalCLM ℂ t)
  have he : P.comp (((D').tensorPairing x.E).comp (e.tensorLeft (N := N))) = Q.comp ((D).tensorPairing z.E) := by
    apply (D).pair_ext z.E
    intro a m b n
    change (D').tensorPairing x.E (e.tensorLeft (N := N) ((D).sideTm z.E.left a m))
      (e.tensorRight (N := N) ((D).sideTm z.E.right b n)) =
      (D).tensorPairing z.E ((D).sideTm z.E.left a m) ((D).sideTm z.E.right b n) t
    rw [tensorLeft_tm, tensorRight_tm, (D').tensorPairing_tm, (D).tensorPairing_tm]
    exact congrArg (fun c : ℂ => c • (m*n)) (e.pairing a b)
  exact congrArg (fun F : (D).Side z.E.left →L[ℂ] (D).Side z.E.right →L[ℂ] N => F ξ v) he

theorem tensor_left_group (g : G) (ξ : (D).Side z.E.left) :
    e.tensorLeft (N := N) ((z.tensorPath ν).cov.group.leftAction.action g ξ) =
      (x.tensorScalar ν).cov.group.leftAction.action g (e.tensorLeft (N := N) ξ) :=
  (D).sideTrans_sideMap_apply D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)
    (CoeffData.actComm z.E.left z.cov.group.leftAction (z.tensor_hUL D (tensorHyp_path N ν)) g)
    (CoeffData.actComm x.E.left x.cov.group.leftAction (x.tensor_hUL D' (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) (e.left_group g) ξ

theorem tensor_right_group (g : G) (ξ : (D).Side z.E.right) :
    e.tensorRight (N := N) ((z.tensorPath ν).cov.group.rightAction.action g ξ) =
      (x.tensorScalar ν).cov.group.rightAction.action g (e.tensorRight (N := N) ξ) :=
  (D).sideTrans_sideMap_apply D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)
    (CoeffData.actComm z.E.right z.cov.group.rightAction (z.tensor_hUR D (tensorHyp_path N ν)) g)
    (CoeffData.actComm x.E.right x.cov.group.rightAction (x.tensor_hUR D' (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) (e.right_group g) ξ

theorem tensor_left_source (a : N) (ξ : (D).Side z.E.left) :
    e.tensorLeft (N := N) ((z.tensorPath ν).cov.left a ξ) =
      (x.tensorScalar ν).cov.left a (e.tensorLeft (N := N) ξ) :=
  (D).sideTrans_sideMap_apply D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)
    (modLL z.E z.tensorSrc) (modLL x.E x.tensorSrc) (mulR N a) (e.left_source 1) ξ

theorem tensor_right_source (a : N) (ξ : (D).Side z.E.right) :
    e.tensorRight (N := N) ((z.tensorPath ν).cov.right.representation a ξ) =
      (x.tensorScalar ν).cov.right.representation a (e.tensorRight (N := N) ξ) :=
  (D).sideTrans_sideMap_apply D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)
    (modRL z.E z.tensorSrc) (modRL x.E x.tensorSrc) (mulL N a) (e.right_source 1) ξ

def tensor : (z.tensorPath ν).Evaluation t (x.tensorScalar ν) where
  left := e.tensorLeft (N := N)
  right := e.tensorRight (N := N)
  left_surjective := e.tensorLeft_surjective (N := N)
  right_surjective := e.tensorRight_surjective (N := N)
  left_ker := e.tensorLeft_ker ν
  right_ker := e.tensorRight_ker ν
  left_coeff := e.tensorLeft_coeff ν
  right_coeff := e.tensorRight_coeff ν
  pairing := e.tensor_pairing ν
  left_group := e.tensor_left_group ν
  right_group := e.tensor_right_group ν
  left_source := e.tensor_left_source ν
  right_source := e.tensor_right_source ν
  left_grading ξ := (D).sideTrans_sideMap_apply D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)
    (modLL z.E z.tensorGr) (modLL x.E x.tensorGr) (ContinuousLinearMap.id ℂ N) e.left_grading ξ
  right_grading ξ := (D).sideTrans_sideMap_apply D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)
    (modRL z.E z.tensorGr) (modRL x.E x.tensorGr) (ContinuousLinearMap.id ℂ N) e.right_grading ξ
  left_op ξ := (D).sideTrans_sideMap_apply D' z.E.left x.E.left e.left (fun _ => t) (fun _ b v hb => e.left_annihilate b v hb)
    (modLL z.E z.tensorOpr) (modLL x.E x.tensorOpr) (ContinuousLinearMap.id ℂ N) e.left_op ξ
  right_op ξ := (D).sideTrans_sideMap_apply D' z.E.right x.E.right e.right (fun _ => t) (fun _ b v hb => e.right_annihilate b v hb)
    (modRL z.E z.tensorOpr) (modRL x.E x.tensorOpr) (ContinuousLinearMap.id ℂ N) e.right_op ξ

end BanachCycle.Evaluation

def BanachHomotopy.tensor {x y : BanachCycle.{w} (trivialComplexAction G) (trivialComplexAction G) L} (h : BanachHomotopy x y) :
    BanachHomotopy (x.tensorScalar ν) (y.tensorScalar ν) where
  path := h.path.tensorPath ν
  start := h.start.tensor ν
  finish := h.finish.tensor ν

end Bost.Lafforgue

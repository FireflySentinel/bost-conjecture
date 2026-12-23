module

public import Bost.Almost.BanachTensor

@[expose] public section

noncomputable section

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe u w

section Scalar

variable {N V V' : Type*} [NonUnitalNormedRing N] [NormedSpace ℂ N]
  [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  (ρ : ℂ →L[ℂ] V →L[ℂ] V) (ρ' : ℂ →L[ℂ] V' →L[ℂ] V')

local notation "D" => CoeffData.scalar N

def scalarTrans (S : V →L[ℂ] V') : (D).Side ρ →L[ℂ] (D).Side ρ' :=
  (D).sideTrans D ρ ρ' S id (fun _ b v hb => by
    change b = 0 at hb
    rw [hb, map_zero, _root_.zero_apply, map_zero])

@[simp] theorem scalarTrans_tm (S : V →L[ℂ] V') (v : V) (n : N) :
    scalarTrans ρ ρ' S ((D).sideTm ρ v n) = (D).sideTm ρ' (S v) n :=
  (D).sideTrans_tm D ρ ρ' S id _ v n

def scalarTransEquiv (S : V ≃L[ℂ] V') : (D).Side ρ ≃L[ℂ] (D).Side ρ' :=
  ContinuousLinearEquiv.equivOfInverse (scalarTrans ρ ρ' S.toContinuousLinearMap)
    (scalarTrans ρ' ρ S.symm.toContinuousLinearMap)
    (fun x => by
      have he : (scalarTrans ρ' ρ S.symm.toContinuousLinearMap).comp
          (scalarTrans ρ ρ' S.toContinuousLinearMap) = ContinuousLinearMap.id ℂ ((D).Side ρ) := by
        apply (D).side_ext ρ
        intro v n
        simp only [ContinuousLinearMap.comp_apply, scalarTrans_tm, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun he x)
    (fun x => by
      have he : (scalarTrans ρ ρ' S.toContinuousLinearMap).comp
          (scalarTrans ρ' ρ S.symm.toContinuousLinearMap) = ContinuousLinearMap.id ℂ ((D).Side ρ') := by
        apply (D).side_ext ρ'
        intro v n
        simp only [ContinuousLinearMap.comp_apply, scalarTrans_tm, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun he x)

@[simp] theorem scalarTransEquiv_apply (S : V ≃L[ℂ] V') (v : (D).Side ρ) :
    scalarTransEquiv ρ ρ' S v = scalarTrans ρ ρ' S.toContinuousLinearMap v := rfl

theorem scalarTrans_intertwine (S : V →L[ℂ] V') (A : commSub ρ ρ) (A' : commSub ρ' ρ')
    (T : N →L[ℂ] N) (h : ∀ v, S (A.1 v) = A'.1 (S v)) (v : (D).Side ρ) :
    scalarTrans ρ ρ' S ((D).sideMap ρ ρ A T v) =
      (D).sideMap ρ' ρ' A' T (scalarTrans ρ ρ' S v) :=
  (D).sideTrans_sideMap_apply D ρ ρ' S id _ A A' T h v

theorem scalarTrans_coeff (S : V →L[ℂ] V') (μ : N →L[ℂ] N →L[ℂ] N)
    (hρe : ∀ v, ρ 1 v = v) (hρe' : ∀ v, ρ' 1 v = v) (hμ : ∀ m, ‖μ m‖ ≤ ‖m‖)
    (h : ∀ c v, S (ρ c v) = ρ' c (S v)) (b : N) (v : (D).Side ρ) :
    scalarTrans ρ ρ' S ((D).sideAct ρ μ hρe hμ b v) =
      (D).sideAct ρ' μ hρe' hμ b (scalarTrans ρ ρ' S v) := by
  have hS (_ : (D).J) (b : ℂ) (v : V) (hb : b = 0) : S (ρ b v) = 0 := by
    rw [hb, map_zero, _root_.zero_apply, map_zero]
  have he := (D).sideTrans_sideAct D ρ ρ' S id hS μ hρe hρe' hμ
    (ContinuousLinearMap.id ℂ N) id (fun _ _ => rfl) h b
  exact DFunLike.congr_fun he v

end Scalar

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  {N : Type u} [NonUnitalCStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (ν : IsometricAction ℂ G N) [ν.StronglyContinuous]



namespace BanachCycle.Iso

variable {x y : BanachCycle.{w} (trivialComplexAction G) (trivialComplexAction G) L} (e : x.Iso y)

local notation "D" => CoeffData.scalar N

theorem tensor_pairing (ξ : (x.tensorScalar ν).E.Left) (v : (x.tensorScalar ν).E.Right) :
    (y.tensorScalar ν).E.pairing
      (scalarTransEquiv x.E.left y.E.left e.left ξ)
      (scalarTransEquiv x.E.right y.E.right e.right v) = (x.tensorScalar ν).E.pairing ξ v := by
  let P := (ContinuousLinearMap.compL ℂ ((D).Side x.E.right) ((D).Side y.E.right) N).flip
    (scalarTrans x.E.right y.E.right e.right.toContinuousLinearMap)
  have he : P.comp (((D).tensorPairing y.E).comp
      (scalarTrans x.E.left y.E.left e.left.toContinuousLinearMap)) = (D).tensorPairing x.E := by
    apply (D).pair_ext x.E
    intro a m b n
    change (D).tensorPairing y.E (scalarTrans x.E.left y.E.left e.left.toContinuousLinearMap
      ((D).sideTm x.E.left a m)) (scalarTrans x.E.right y.E.right e.right.toContinuousLinearMap
      ((D).sideTm x.E.right b n)) = (D).tensorPairing x.E ((D).sideTm x.E.left a m) ((D).sideTm x.E.right b n)
    rw [scalarTrans_tm, scalarTrans_tm, (D).tensorPairing_tm, (D).tensorPairing_tm]
    exact congrArg (fun c : ℂ => (D).ι c (m*n)) (e.pairing a b)
  exact congrArg (fun F : (D).Side x.E.left →L[ℂ] (D).Side x.E.right →L[ℂ] N => F ξ v) he

def tensor : (x.tensorScalar ν).Iso (y.tensorScalar ν) where
  left := scalarTransEquiv x.E.left y.E.left e.left
  right := scalarTransEquiv x.E.right y.E.right e.right
  left_coeff b ξ := scalarTrans_coeff x.E.left y.E.left e.left.toContinuousLinearMap
    (mulL N) (x.tensor_hL D) (y.tensor_hL D) norm_mulL_le e.left_coeff b ξ
  right_coeff b ξ := scalarTrans_coeff x.E.right y.E.right e.right.toContinuousLinearMap
    (mulR N) (x.tensor_hR D) (y.tensor_hR D) norm_mulR_le e.right_coeff b ξ
  pairing := e.tensor_pairing ν
  left_group g ξ := scalarTrans_intertwine x.E.left y.E.left e.left.toContinuousLinearMap
    (CoeffData.actComm x.E.left x.cov.group.leftAction (x.tensor_hUL D (tensorHyp_scalar N ν)) g)
    (CoeffData.actComm y.E.left y.cov.group.leftAction (y.tensor_hUL D (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) (e.left_group g) ξ
  right_group g ξ := scalarTrans_intertwine x.E.right y.E.right e.right.toContinuousLinearMap
    (CoeffData.actComm x.E.right x.cov.group.rightAction (x.tensor_hUR D (tensorHyp_scalar N ν)) g)
    (CoeffData.actComm y.E.right y.cov.group.rightAction (y.tensor_hUR D (tensorHyp_scalar N ν)) g)
    (isoCLM ν g) (e.right_group g) ξ
  left_source a ξ := scalarTrans_intertwine x.E.left y.E.left e.left.toContinuousLinearMap
    (modLL x.E x.tensorSrc) (modLL y.E y.tensorSrc) (mulR N a) (e.left_source 1) ξ
  right_source a ξ := scalarTrans_intertwine x.E.right y.E.right e.right.toContinuousLinearMap
    (modRL x.E x.tensorSrc) (modRL y.E y.tensorSrc) (mulL N a) (e.right_source 1) ξ
  left_grading ξ := scalarTrans_intertwine x.E.left y.E.left e.left.toContinuousLinearMap
    (modLL x.E x.tensorGr) (modLL y.E y.tensorGr) (ContinuousLinearMap.id ℂ N) e.left_grading ξ
  right_grading ξ := scalarTrans_intertwine x.E.right y.E.right e.right.toContinuousLinearMap
    (modRL x.E x.tensorGr) (modRL y.E y.tensorGr) (ContinuousLinearMap.id ℂ N) e.right_grading ξ
  left_op ξ := scalarTrans_intertwine x.E.left y.E.left e.left.toContinuousLinearMap
    (modLL x.E x.tensorOpr) (modLL y.E y.tensorOpr) (ContinuousLinearMap.id ℂ N) e.left_op ξ
  right_op ξ := scalarTrans_intertwine x.E.right y.E.right e.right.toContinuousLinearMap
    (modRL x.E x.tensorOpr) (modRL y.E y.tensorOpr) (ContinuousLinearMap.id ℂ N) e.right_op ξ

end BanachCycle.Iso

def BanachKK.tensorScalar : BanachKK.{w} (trivialComplexAction G) (trivialComplexAction G) L → BanachKK.{max w u} ν ν L :=
  BanachKK.lift (fun x => (x.tensorScalar ν).toKK)
    (fun _ _ h => BanachCycle.toKK_eq_of_homotopy (h.tensor ν))
    (fun _ _ e => BanachCycle.toKK_eq_of_iso (e.tensor ν))

@[simp] theorem BanachKK.tensorScalar_toKK (x : BanachCycle.{w} (trivialComplexAction G) (trivialComplexAction G) L) :
    BanachKK.tensorScalar ν x.toKK = (x.tensorScalar ν).toKK := rfl

end Bost.Lafforgue

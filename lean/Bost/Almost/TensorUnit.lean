module

public import Bost.Almost.ScalarInto
public import Bost.Almost.BanachTensorIso
public import Bost.Lafforgue.Banach.Functor

@[expose] public section

noncomputable section

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe u

variable {N : Type u} [NonUnitalCStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

local notation "D" => CoeffData.scalar N

section Collapse

variable (ρ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)

omit [PartialOrder N] [StarOrderedRing N] in
theorem norm_collapseScalar_input (z : ℂ) (n : N) :
    ‖(ContinuousLinearMap.lsmul ℂ ℂ z) n‖ ≤ ‖z‖ * ‖n‖ :=
  (norm_smul z n).le

def collapseScalar : (D).Side ρ →L[ℂ] N :=
  scalarInto ρ (ContinuousLinearMap.lsmul ℂ ℂ) norm_collapseScalar_input

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem collapseScalar_tm (z : ℂ) (n : N) :
    collapseScalar ρ ((D).sideTm ρ z n) = z • n :=
  scalarInto_tm ρ _ _ z n

def collapseScalarEquiv : (D).Side ρ ≃L[ℂ] N :=
  ContinuousLinearEquiv.equivOfInverse (collapseScalar ρ) ((D).sideTmL ρ 1)
    (fun x => by
      have he : ((D).sideTmL ρ 1).comp (collapseScalar ρ) = ContinuousLinearMap.id ℂ ((D).Side ρ) := by
        apply (D).side_ext ρ
        intro z n
        rw [ContinuousLinearMap.comp_apply, collapseScalar_tm, CoeffData.sideTmL_apply,
          CoeffData.sideTm_smul_right, ← CoeffData.sideTm_smul_left, smul_eq_mul, mul_one,
          ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun he x)
    (fun n => by rw [CoeffData.sideTmL_apply, collapseScalar_tm, one_smul])

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem collapseScalarEquiv_apply (x : (D).Side ρ) :
    collapseScalarEquiv ρ x = collapseScalar ρ x := rfl

set_option backward.isDefEq.respectTransparency false in
omit [PartialOrder N] [StarOrderedRing N] in
theorem collapseScalar_sideMap (S : commSub ρ ρ) (T R : N →L[ℂ] N)
    (h : ∀ (z : ℂ) (n : N), S.val z • T n = R (z • n)) (x : (D).Side ρ) :
    collapseScalar ρ ((D).sideMap ρ ρ S T x) = R (collapseScalar ρ x) := by
  have he : (collapseScalar ρ).comp ((D).sideMap ρ ρ S T) =
      R.comp (collapseScalar ρ) := by
    apply (D).side_ext ρ
    intro z n
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      CoeffData.sideMap_tm, collapseScalar_tm, collapseScalar_tm]
    exact h z n
  exact DFunLike.congr_fun he x

end Collapse

variable {G : Type*} [Group G] [TopologicalSpace G] (L : ContinuousLength G)
  (ν : IsometricAction ℂ G N) [ν.StronglyContinuous]

theorem scalar_approx_left (b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℂ, ‖e‖ ≤ 1 ∧ ‖e*b-b‖ < ε :=
  ⟨1, norm_one.le, by simpa using hε⟩

theorem scalar_approx_right (b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℂ, ‖e‖ ≤ 1 ∧ ‖b*e-b‖ < ε :=
  ⟨1, norm_one.le, by simpa using hε⟩

abbrev scalarBanachUnit : BanachCycle.{0} (trivialComplexAction G) (trivialComplexAction G) L :=
  BanachCycle.unit (trivialComplexAction G) L scalar_approx_left scalar_approx_right

local notation "U" => scalarBanachUnit L
local notation "X" => BanachCycle.tensorScalar ν (scalarBanachUnit L)
local notation "Y" => BanachCycle.unit ν L (fun b {_} => cstar_approx_left N b _) (fun b {_} => cstar_approx_right N b _)

theorem collapseUnit_pairing (ξ : (X).E.Left) (v : (X).E.Right) :
    collapseScalar (U).E.left ξ * collapseScalar (U).E.right v = (X).E.pairing ξ v := by
  let P := (ContinuousLinearMap.compL ℂ (X).E.Right N N).flip (collapseScalar (U).E.right)
  have he : P.comp ((mulL N).comp (collapseScalar (U).E.left)) = (X).E.pairing := by
    apply (D).pair_ext (U).E
    intro z m w n
    change collapseScalar (U).E.left ((D).sideTm (U).E.left z m) *
      collapseScalar (U).E.right ((D).sideTm (U).E.right w n) =
      (D).tensorPairing (U).E ((D).sideTm (U).E.left z m) ((D).sideTm (U).E.right w n)
    let a : ℂ := z
    let b : ℂ := w
    calc
      _ = (a • m) * (b • n) :=
        congrArg₂ (· * ·) (collapseScalar_tm (N := N) (U).E.left a m)
          (collapseScalar_tm (N := N) (U).E.right b n)
      _ = (a*b) • (m*n) := smul_mul_smul_comm a m b n
      _ = _ := ((D).tensorPairing_tm (U).E z m w n).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun he ξ) v

set_option backward.isDefEq.respectTransparency false in
def BanachCycle.tensorScalar_unit :
    (X).Iso (Y) where
  left := collapseScalarEquiv (U).E.left
  right := collapseScalarEquiv (U).E.right
  left_coeff b ξ := scalarInto_coeff (U).E.left (ContinuousLinearMap.lsmul ℂ ℂ)
    (fun (z : ℂ) (n : N) => (norm_smul z n).le) (mulL N) ((U).tensor_hL D) norm_mulL_le
    b (mulL N b) (fun z n => (mul_smul_comm (show ℂ from z) b n).symm) ξ
  right_coeff b v := scalarInto_coeff (U).E.right (ContinuousLinearMap.lsmul ℂ ℂ)
    (fun (z : ℂ) (n : N) => (norm_smul z n).le) (mulR N) ((U).tensor_hR D) norm_mulR_le
    b (mulR N b) (fun z n => (smul_mul_assoc (show ℂ from z) n b).symm) v
  pairing := collapseUnit_pairing L ν
  left_group g ξ := by
    let S := CoeffData.actComm (U).E.left (U).cov.group.leftAction
      ((U).tensor_hUL D (tensorHyp_scalar N ν)) g
    let T := isoCLM ν g
    change collapseScalar (U).E.left ((D).sideMap (U).E.left (U).E.left S T ξ) =
      T (collapseScalar (U).E.left ξ)
    exact collapseScalar_sideMap (U).E.left S T T (fun z n => (ν.map_smul g z n).symm) ξ
  right_group g v := by
    let S := CoeffData.actComm (U).E.right (U).cov.group.rightAction
      ((U).tensor_hUR D (tensorHyp_scalar N ν)) g
    let T := isoCLM ν g
    change collapseScalar (U).E.right ((D).sideMap (U).E.right (U).E.right S T v) =
      T (collapseScalar (U).E.right v)
    exact collapseScalar_sideMap (U).E.right S T T (fun z n => (ν.map_smul g z n).symm) v
  left_source a ξ := collapseScalar_sideMap (U).E.left (modLL (U).E (U).tensorSrc)
    (mulR N a) (mulR N a) (fun z n => by
      let b : ℂ := z
      change (b * 1) • (n*a) = (b • n)*a
      rw [mul_one, smul_mul_assoc]) ξ
  right_source a v := collapseScalar_sideMap (U).E.right (modRL (U).E (U).tensorSrc)
    (mulL N a) (mulL N a) (fun z n => by
      let b : ℂ := z
      change (1*b) • (a*n) = a*(b • n)
      rw [one_mul, mul_smul_comm]) v
  left_grading ξ := by
    let S := modLL (U).E (U).tensorGr
    change collapseScalar (U).E.left ((D).sideMap (U).E.left (U).E.left S
      (ContinuousLinearMap.id ℂ N) ξ) = collapseScalar (U).E.left ξ
    exact collapseScalar_sideMap (U).E.left S (ContinuousLinearMap.id ℂ N)
      (ContinuousLinearMap.id ℂ N) (fun _ _ => rfl) ξ
  right_grading v := by
    let S := modRL (U).E (U).tensorGr
    change collapseScalar (U).E.right ((D).sideMap (U).E.right (U).E.right S
      (ContinuousLinearMap.id ℂ N) v) = collapseScalar (U).E.right v
    exact collapseScalar_sideMap (U).E.right S (ContinuousLinearMap.id ℂ N)
      (ContinuousLinearMap.id ℂ N) (fun _ _ => rfl) v
  left_op ξ := collapseScalar_sideMap (U).E.left (modLL (U).E (U).tensorOpr)
    (ContinuousLinearMap.id ℂ N) 0 (fun z n => by change (0 : ℂ) • n = (0 : N); rw [zero_smul]) ξ
  right_op v := collapseScalar_sideMap (U).E.right (modRL (U).E (U).tensorOpr)
    (ContinuousLinearMap.id ℂ N) 0 (fun z n => by change (0 : ℂ) • n = (0 : N); rw [zero_smul]) v

end Bost.Lafforgue

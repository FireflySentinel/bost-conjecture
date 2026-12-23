module

public import Bost.KK.BottDirac.Spinor
public import Bost.KK.BottDirac.Commutator

@[expose] public section
noncomputable section
open scoped BoundedContinuousFunction
open ContinuousLinearMap
open Bost.KK.BottClifford

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

theorem coord_commutator_compact (j : Fin 8) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : IsCompactOperator (coord 𝕜 j * mulOp f-mulOp f*coord 𝕜 j) := by
  let g := complexFunction 𝕜 f
  have h (x : EucL2 𝕜) : (coord 𝕜 j * mulOp f-mulOp f*coord 𝕜 j) x = back 𝕜 ((diracCoord j * mulOp g - mulOp g * diracCoord j) (front 𝕜 x)) := by
    have he : front 𝕜 ((coord 𝕜 j * mulOp f-mulOp f*coord 𝕜 j) x) = (diracCoord j * mulOp g - mulOp g * diracCoord j) (front 𝕜 x) := by
      change front 𝕜 (coord 𝕜 j (mulOp f x)-mulOp f (coord 𝕜 j x)) = _
      rw [map_sub,coord_front,front_mulOp,front_mulOp,coord_front]
      rfl
    rw [← he,back_front]
  convert ((diracCoord_commutator_compact j g (complexFunction_vanishes 𝕜 f hf)).comp_clm (front 𝕜)).clm_comp (back 𝕜) using 1
  funext x
  exact h x

theorem F_defect_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : IsCompactOperator (rep 𝕜 f * (1-F 𝕜 * F 𝕜) : SOp 𝕜) := by
  have he : rep 𝕜 f * (1-F 𝕜 * F 𝕜) = tensorMat 𝕜 1 (mulOp f * qCoord 𝕜 1 zero_lt_one) := by
    rw [F_defect,rep,Q,tensorMat_mul,one_mul]
  rw [he]
  exact tensorMat_compact 𝕜 1 (qCoord_local_compact 𝕜 1 zero_lt_one f hf)

theorem F_commutator_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : IsCompactOperator (F 𝕜 * rep 𝕜 f-rep 𝕜 f * F 𝕜) := by
  have he : F 𝕜 * rep 𝕜 f-rep 𝕜 f * F 𝕜 = ∑ i, tensorMat 𝕜 (D 𝕜 i) (coord 𝕜 i * mulOp f-mulOp f * coord 𝕜 i) := by
    simp [F,Fterm,rep,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,tensorMat_mul,tensorMat_sub_right]
  rw [he]
  generalize Finset.univ (α := Fin 8) = s
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : SOp 𝕜))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tensorMat_compact 𝕜 _ (coord_commutator_compact 𝕜 i f hf)).add ih

end Bost.KK.BottDirac

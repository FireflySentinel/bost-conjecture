module

public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u

variable {B : Type u} [NonUnitalCStarAlgebra B] (H : HilbertModule ℂ B)

theorem adjointable_right (T : H.adjointable) (b : B) (x : H.V) :
    T.val (H.right b x) = H.right b (T.val x) := by
  refine H.eq_of_inner_eq fun y => ?_
  have h (z : H.V) : H.inner y (T.val z) = H.inner ((star T).val y) z := by
    have h := H.isAdjoint_star (star T) y z
    rw [_root_.star_star] at h
    exact h.symm
  rw [h, H.inner_right, H.inner_right, ← h]

variable (S : Submodule ℂ H.V) (hS : IsClosed (S : Set H.V))
  (hr : ∀ (b : B), ∀ x ∈ S, H.right b x ∈ S)

include hS in
theorem completeSubmodule : CompleteSpace S := hS.completeSpace_coe

def restrictedRight : B →L[ℂ] (S →L[ℂ] S) :=
  LinearMap.mkContinuous
    { toFun := fun b => ((H.right b).comp S.subtypeL).codRestrict S fun x => hr b _ x.property
      map_add' := fun b c => by
        refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
        change H.right (b + c) x.val = H.right b x.val + H.right c x.val
        rw [map_add, add_apply]
      map_smul' := fun r b => by
        refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
        change H.right (r • b) x.val = r • H.right b x.val
        rw [map_smul, smul_apply] }
    1 fun b => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      rw [one_mul]
      exact H.right_bound b x.val

def submoduleHilbert : HilbertModule ℂ B :=
  letI := completeSubmodule H S hS
  { V := S
    right := restrictedRight H S hr
    right_mul := fun b c x => Subtype.ext (H.right_mul b c x.val)
    right_bound := fun b x => H.right_bound b x.val
    inner := fun x y => H.inner x.val y.val
    inner_add := fun x y z => H.inner_add x.val y.val z.val
    inner_smul := fun r x y => H.inner_smul r x.val y.val
    inner_right := fun x y b => H.inner_right x.val y.val b
    inner_star := fun x y => H.inner_star x.val y.val
    inner_positive := fun x => H.inner_positive x.val
    inner_norm := fun x => H.inner_norm x.val
    inner_bound := fun x y => H.inner_bound x.val y.val }

end Bost.Amenable.HigsonKasparov.ProperExtension

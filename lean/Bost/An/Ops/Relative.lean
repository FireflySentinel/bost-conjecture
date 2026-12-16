import Bost.An.Ops.Space

/-! # The relative state space and its clock -/

noncomputable section
open Function Filter
namespace Bost.An.Ops.space
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

def reset (u : space C p) := (realize_reset u).choose

theorem reset_eq (u : space C p) : Reset u.val (reset u).val := (realize_reset u).choose_spec

def P : AddMonoid.End (space C p) := AddMonoidHom.mk' reset (by
  intro u v
  apply sub_eq_iff_eq_add.mp
  apply Subtype.ext
  apply ((reset_eq (u+v)).sub (reset_eq v)).unique (reset_eq u)
  intro j _ _
  change u.val j + v.val j - v.val j = _
  rw [add_sub_cancel_right])

theorem reset_congr {u v : space C p} (h : RestrictEq u.val v.val) : P u = P v :=
  Subtype.ext ((reset_eq u).unique (reset_eq v) h)

theorem diff_congr {u v : space C p} (h : RestrictEq u.val v.val) :
    RestrictEq (D u).val (D v).val := by
  intro j hj hj'
  have he (z : ℤ → ℝ) (hz : Ordered z) (hz' : z 0 = 0) (J : Finset ℤ) (hJ : J ⊆ j.I) :
      rep u j.x j.c z J = rep v j.x j.c z J := by
    let k : Row H := ⟨j.x,j.c,z,hz,J,fun i hi => j.old _ (hJ hi)⟩
    exact ((test u).read k).trans ((h k hz' (fun h => hj' (hJ h))).trans ((test v).read k).symm)
  change (diff u).val j = (diff v).val j
  rw [(test u).diff,(test v).diff,cov,cov,Gr.add_apply,Gr.add_apply]
  congr 1
  · rw [d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [j.hv.perturb i (j.old i hi)] with t ht
    have h0 : 0 ≠ i := fun e => hj' (e.symm ▸ hi)
    exact he _ ht (by rw [update_of_ne h0,hj]) _ (Finset.erase_subset _ _)
  exact Gr.mul_congr (fun _ _ => rfl) (he j.v j.hv hj)

variable (C p)
def relative : AddSubgroup (space C p) := P.range

def eval : space C p →+ relative C p := P.rangeRestrict

theorem retract (v : relative C p) : eval C p v.val = v := by
  obtain ⟨u,hu⟩ := v.property
  apply Subtype.ext
  change P v.val = v.val
  rw [← hu]
  exact (reset_congr (reset_eq u).restrict).symm

def clock : Clock (space C p) (relative C p) where
  d := D
  D := (eval C p).comp (D.comp (relative C p).subtype)
  eval := eval C p
  ext := (relative C p).subtype
  slope := ((D - P * D) : AddMonoid.End (space C p)).comp (relative C p).subtype
  retract := retract C p
  chain u := Subtype.ext (reset_congr (diff_congr (reset_eq u).restrict))
  diff v := by
    change D v.val = P (D v.val) + (D v.val - P (D v.val))
    abel

def ops := (domain C p).paths.calculus (clock C p)
end Bost.An.Ops.space

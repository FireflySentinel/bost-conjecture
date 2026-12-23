module

public import Bost.LocallyCompact.HaarPathTest

@[expose] public section

noncomputable section
open Function Filter

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr

variable {H : Type} [Group H] {M A : Type*} [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : MeasureTheory.Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

def reset (u : haarPathSpace C μ g W) := (realize_reset u).choose

theorem reset_eq (u : haarPathSpace C μ g W) : Reset u.val (reset u).val := (realize_reset u).choose_spec

def P : AddMonoid.End (haarPathSpace C μ g W) := AddMonoidHom.mk' reset (by
  intro u v
  apply sub_eq_iff_eq_add.mp
  apply Subtype.ext
  apply ((reset_eq (u+v)).sub (reset_eq v)).unique (reset_eq u)
  intro j _ _
  change u.val j+v.val j-v.val j = _
  rw [add_sub_cancel_right])

theorem reset_congr {u v : haarPathSpace C μ g W} (h : RestrictEq u.val v.val) : P u = P v :=
  Subtype.ext ((reset_eq u).unique (reset_eq v) h)

theorem diff_congr {u v : haarPathSpace C μ g W} (h : RestrictEq u.val v.val) :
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

variable (C μ g W)

def relative : AddSubgroup (haarPathSpace C μ g W) := P.range

def eval : haarPathSpace C μ g W →+ relative C μ g W := P.rangeRestrict

theorem retract (v : relative C μ g W) : eval C μ g W v.val = v := by
  obtain ⟨u,hu⟩ := v.property
  apply Subtype.ext
  change P v.val = v.val
  rw [← hu]
  exact (reset_congr (reset_eq u).restrict).symm

def clock : Clock (haarPathSpace C μ g W) (relative C μ g W) where
  d := D
  D := (eval C μ g W).comp (D.comp (relative C μ g W).subtype)
  eval := eval C μ g W
  ext := (relative C μ g W).subtype
  slope := ((D-P*D) : AddMonoid.End (haarPathSpace C μ g W)).comp (relative C μ g W).subtype
  retract := retract C μ g W
  chain u := Subtype.ext (reset_congr (diff_congr (reset_eq u).restrict))
  diff v := by
    change D v.val = P (D v.val)+(D v.val-P (D v.val))
    abel

def ops := (domain C μ g W).integralPaths.calculus (clock C μ g W)

end Bost.LocallyCompact.haarPathSpace

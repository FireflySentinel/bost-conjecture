import Bost.An.Ops.Products

/-! # Actions of the elementary operators on absolute and relative rows -/
noncomputable section
open Function Filter
namespace Bost.An.Ops.space
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

theorem D_apply (u : space C p) (j : Row H) :
    (D u).val j = cov (C.liftForm A j.x.b 0) (rep u j.x j.c) j.v j.I := (test u).diff j

theorem D_square (u : space C p) (j : Row H) :
    (D (D u)).val j = (mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v) *
      rep u j.x j.c j.v) j.I := by
  let a := C.liftForm A j.x.b 0
  let f := rep u j.x j.c
  have he (v : ℤ → ℝ) (hv : Ordered v) (I : Finset ℤ) (hI : I ⊆ j.I) :
      rep (D u) j.x j.c v I = cov a f v I := by
    let k : Row H := ⟨j.x,j.c,v,hv,I,fun i hi => j.old _ (hI hi)⟩
    exact ((test (D u)).read k).trans (D_apply u k)
  rw [D_apply]
  change cov a _ _ _ = _
  have hs : cov a (cov a f) j.v =
      mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v) * f j.v :=
    C.cov_square j.x.tame 0 ((test u).smooth j.x j.c) j.v
  change _ = (mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v) * f j.v) j.I
  rw [← hs]
  conv_lhs => rw [cov,Gr.add_apply]
  conv_rhs => rw [cov,Gr.add_apply]
  congr 1
  · rw [d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [j.hv.perturb i (j.old i hi)] with t ht
    exact he _ ht _ (Finset.erase_subset _ _)
  exact Gr.mul_congr (fun _ _ => rfl) (he j.v j.hv)

theorem H_apply (u : space C p) (j : Row H) :
    ((ops C p).h u).val j =
      (mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v - 1) *
        rep u j.x j.c j.v) j.I := by
  change (D (D u)).val j - u.val j = _
  rw [D_square,← (test u).read j,map_sub,map_one,sub_mul,one_mul,Gr.sub_apply]
  rfl

theorem E_apply (u : space C p) (j : Row H) {B : ℝ}
    (hl : limit u ≤ B) (hb : j.v 0 < B) :
    HasSum (fun g => p (j.c⁻¹*g) * (rep u).segment C B j.x g j.v j.I) ((E u).val j) :=
  (test u).integral j B hl hb

theorem cut_apply (T : AddMonoid.End (space C p)) (u : relative C p) (j : Row H)
    (hj : j.v 0 = 0) (hi : 0 ∉ j.I) :
    (((ops C p).cut T) u).val.val j = (T u.val).val j :=
  ((reset_eq (T u.val)).restrict j hj hi).symm

theorem ext_apply (u : relative C p) : Reset u.val.val u.val.val := by
  have h : P u.val = u.val := congrArg Subtype.val (retract C p u)
  have he : Reset u.val.val (P u.val).val := reset_eq _
  rwa [h] at he

abbrev Index (C : Conn H) (p : H → A) :=
  relative C p × {j : Row H // j.v 0 = 0 ∧ 0 ∉ j.I}

def probe (i : Index C p) : AddMonoid.End (relative C p) →+ A where
  toFun T := (T i.1).val.val i.2.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem separate (T U : AddMonoid.End (relative C p))
    (h : ∀ i, probe i T = probe i U) : T = U := by
  apply AddMonoidHom.ext
  intro u
  apply Subtype.ext
  apply Subtype.ext
  apply (ext_apply (T u)).unique (ext_apply (U u))
  intro j hj hI
  exact h (u,⟨j,hj,hI⟩)

open PowerSeries

def Realizes (a : PowerSeries (AddMonoid.End (relative C p)))
    (T : AddMonoid.End (relative C p)) :=
  ∀ i : Index C p, HasSum (fun n => probe i (coeff n a)) (probe i T)

def Absolute (a : PowerSeries (AddMonoid.End (relative C p))) :=
  ∀ i : Index C p, Summable fun n => ‖probe i (coeff n a)‖

theorem identities (R S : AddMonoid.End (relative C p))
    (hc : Absolute (ops C p).commError) (hs : Absolute (ops C p).sqError)
    (hrs : Realizes ((ops C p).rs * (ops C p).ss) (R*S))
    (hsr : Realizes ((ops C p).ss * (ops C p).rs) (S*R))
    (hss : Realizes ((ops C p).ss ^ 2) (S^2))
    (hrr : Realizes ((ops C p).rs ^ 2) (R^2))
    (hrrr : Realizes ((ops C p).rs ^ 3) (R^3)) :
    R*S = S*R ∧ S^2 = R^2-R^3 :=
  (ops C p).product_identities probe separate R S
    (fun i => (hc i).of_norm) (fun i => (hs i).of_norm) hrs hsr hss hrr hrrr

end Bost.An.Ops.space

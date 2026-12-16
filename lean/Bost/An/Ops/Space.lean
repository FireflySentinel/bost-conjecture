import Bost.An.Ops.Reset

/-! # Smooth vectors as a concrete additive subgroup of functions on rows -/
noncomputable section
namespace Bost.An.Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable (C : Conn H) (p : H → A)

def Stable (r : Row H → A) : Prop :=
  ∃ T : List (Option Bool) → Row H → A, T [] = r ∧
    ∀ w, ∃ F L, Test C p F L (T w) (T (some false::w)) (T (some true::w)) ∧ Reset (T w) (T (none::w))

variable {C p}
theorem Stable.zero : Stable C p 0 :=
  ⟨fun _ => 0,rfl,fun _ => ⟨0,0,Test.zero C p,Reset.zero⟩⟩

variable [CompleteSpace A]

theorem Stable.sub {r s : Row H → A} (hr : Stable C p r) (hs : Stable C p s) :
    Stable C p (r-s) := by
  obtain ⟨T,rfl,hT⟩ := hr
  obtain ⟨S,rfl,hS⟩ := hs
  refine ⟨T-S,rfl,fun w => ?_⟩
  obtain ⟨F,L,hF⟩ := hT w
  obtain ⟨G,M,hG⟩ := hS w
  exact ⟨_,_,hF.1.sub hG.1,hF.2.sub hG.2⟩

variable (C p)
def space : AddSubgroup (Row H → A) where
  carrier := {r | Stable C p r}
  zero_mem' := Stable.zero
  neg_mem' := fun {r} h => by
    change Stable C p (-r)
    simpa using Stable.sub Stable.zero h
  add_mem' := fun {r s} hr hs => by
    change Stable C p (r+s)
    simpa using Stable.sub hr (Stable.sub Stable.zero hs)

namespace space
variable {C p}

theorem realize (u : space C p) : ∃ F L, ∃ d e : space C p,
    Test C p F L u.val d.val e.val := by
  obtain ⟨T,h,hT⟩ := u.property
  have hs (i : Option Bool) : Stable C p (T [i]) :=
    ⟨fun w => T (w ++ [i]),rfl,fun w => hT (w ++ [i])⟩
  obtain ⟨F,L,hF⟩ := hT []
  exact ⟨F,L,⟨_,hs (some false)⟩,⟨_,hs (some true)⟩,h ▸ hF.1⟩

theorem realize_reset (u : space C p) : ∃ s : space C p, Reset u.val s.val := by
  obtain ⟨T,h,hT⟩ := u.property
  have hs : Stable C p (T [none]) :=
    ⟨fun w => T (w ++ [none]),rfl,fun w => hT (w ++ [none])⟩
  obtain ⟨_,_,hF⟩ := hT []
  exact ⟨⟨_,hs⟩,h ▸ hF.2⟩

def rep (u : space C p) := (realize u).choose
def limit (u : space C p) := (realize u).choose_spec.choose
def diff (u : space C p) := (realize u).choose_spec.choose_spec.choose
def intg (u : space C p) := (realize u).choose_spec.choose_spec.choose_spec.choose

theorem test (u : space C p) : Test C p (rep u) (limit u) u.val (diff u).val (intg u).val :=
  (realize u).choose_spec.choose_spec.choose_spec.choose_spec

theorem add (u v : space C p) :
    diff (u+v) = diff u + diff v ∧ intg (u+v) = intg u + intg v := by
  have h := ((test (u+v)).sub (test v)).unique (test u)
    (congrArg Subtype.val (add_sub_cancel_right u v))
  exact ⟨(sub_eq_iff_eq_add.mp (Subtype.ext h.1)),(sub_eq_iff_eq_add.mp (Subtype.ext h.2))⟩

def D : AddMonoid.End (space C p) := AddMonoidHom.mk' diff (fun u v => (add u v).1)
def E : AddMonoid.End (space C p) := AddMonoidHom.mk' intg (fun u v => (add u v).2)

variable (C p)

def domain : Domain C p (space C p) where
  F := rep
  zero := (test _).read
  add u v j := by rw [(test _).read,(test _).read,(test _).read]; rfl
  separate u v h := Subtype.ext (funext fun j =>
    ((test u).read j).symm.trans ((h j).trans ((test v).read j)))
  smooth u x c := ((test u).smooth x c).of_le (by norm_num)
  limit := limit
  top u := (test u).top
  face u := (test u).face
  corner u j := by rw [(test _).read]; exact (test u).corner j
  d := D
  e := E
  diff u j := ((test _).read j).trans ((test u).diff j)
  integral u j B hl hb := by rw [(test _).read]; exact (test u).integral j B hl hb
  normal u := (test u).normal

def Y : AddMonoid.End (space C p) := (domain C p).y

theorem curvature (u : space C p) (j : Row H) :
    HasSum (fun g => p (j.c⁻¹*g) * (rep u).curvature C
      ((domain C p).bound j u) j.x g j.v j.I) ((Y C p u).val j) := by
  rw [← (test (Y C p u)).read j]
  exact (domain C p).bend_sum j u

end space
end Bost.An.Ops

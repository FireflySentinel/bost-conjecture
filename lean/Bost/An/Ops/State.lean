import Bost.An.Ops.Deriv

/-! # Projected states on the space of histories -/

noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {U : Type*} [AddCommGroup U]

structure Row (H : Type) where
  x : History H
  c : H
  v : ℤ → ℝ
  hv : Ordered v
  I : Finset ℤ
  old : ∀ i ∈ I, i ≤ 0

abbrev State (H : Type) (A : Type*) := History H → H → (ℤ → ℝ) → Gr A

namespace State
variable (F : State H A) (C : Conn H)

def front (x : History H) (g : H) :=
  pull (Reidx.shift 1) (F (x.next g) g)

def transport (x : History H) (g : H) := C.along (x.extend g) (F.front x g)

def segment (B : ℝ) (x : History H) (g : H) :=
  segInt B (F.transport C x g)

def curvature (B : ℝ) (x : History H) (g : H) :=
  segInt B (C.bend (x.extend g) (F.front x g))

def read (j : Row H) := F j.x j.c j.v j.I

end State

structure Domain (C : Conn H) (p : H → A) (U : Type*) [AddCommGroup U] where
  F : U → State H A
  zero : ∀ j : Row H, (F 0).read j = 0
  add : ∀ u v (j : Row H), (F (u+v)).read j = (F u).read j + (F v).read j
  separate : ∀ u u', (∀ j : Row H, (F u).read j = (F u').read j) → u = u'
  smooth : ∀ u x c, GCD 1 (F u x c)
  limit : U → ℝ
  top : ∀ u x c v, limit u ≤ v 0 → F u x c v = 0
  face : ∀ u (j : Row H) g, seam ((F u).front j.x g) j.v j.I = F u j.x g j.v j.I
  corner : ∀ u (j : Row H),
    HasSum (fun g => p (j.c⁻¹*g) * F u j.x g j.v j.I) ((F u).read j)
  d : AddMonoid.End U
  e : AddMonoid.End U
  diff : ∀ u (j : Row H),
    (F (d u)).read j = cov (C.liftForm A j.x.b 0) (F u j.x j.c) j.v j.I
  integral : ∀ u (j : Row H) B, limit u ≤ B → j.v 0 < B →
    HasSum (fun g => p (j.c⁻¹*g) * (F u).segment C B j.x g j.v j.I) ((F (e u)).read j)
  normal : ∀ u (j : Row H) B, limit u ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    Normal (fun g => p (j.c⁻¹*g)) ((F u).segment C B j.x) j.v i (j.I.erase i)

namespace Domain
variable {C : Conn H} {p : H → A} (q : Domain C p U)

def bound (j : Row H) (u : U) := max (max (q.limit u) (q.limit (q.d u))) (j.v 0+1)

theorem le_bound (j : Row H) (u : U) :
    q.limit u ≤ q.bound j u ∧ q.limit (q.d u) ≤ q.bound j u ∧ j.v 0 < q.bound j u := by
  unfold bound
  exact ⟨le_sup_of_le_left le_sup_left,le_sup_of_le_left le_sup_right,
    lt_of_lt_of_le (by linarith : j.v 0 < j.v 0 + 1) le_sup_right⟩

def row (j : Row H) : U →+ A where
  toFun u := (q.F u).read j
  map_zero' := q.zero j
  map_add' u v := q.add u v j

def step (j : Row H) (u : U) (g : H) : Step H A where
  b := j.x.extend g
  tame := j.x.tame_extend g
  last := by simp [History.extend]
  g := 1
  v := j.v
  I := j.I
  old i hi := by have := j.old i hi; omega
  B := q.bound j u
  bound := (q.le_bound j u).2.2.le
  f := q.F u (j.x.next g) g
  smooth := q.smooth _ _ _
  top := by
    rw [pull,push_shift_apply,q.top,Gr.zero_apply]
    change q.limit u ≤ update j.v 1 (q.bound j u) (0+1)
    simpa using (q.le_bound j u).1
  weight := AddMonoidHom.mulLeft (p (j.c⁻¹*g))

theorem face_sum (j : Row H) (u : U) :
    HasSum (fun g => (q.step j u g).face) (q.row j u) := by
  refine (q.corner u j).congr_fun fun g => ?_
  change p (j.c⁻¹*g) * seam ((q.F u).front j.x g) j.v j.I = _
  rw [q.face]

theorem ed_sum (j : Row H) (u : U) :
    HasSum (fun g => (q.step j u g).ed C) (q.row j (q.e (q.d u))) := by
  obtain ⟨_,hd,hv⟩ := q.le_bound j u
  refine (q.integral _ j _ hd hv).congr_fun fun g => ?_
  have ht : (q.step j u g).terminal = (j.x.next g).b := by
    funext i
    change 1 * j.x.extend g (i+1) = _
    rw [one_mul]; rfl
  rw [Step.ed,ht]
  change p (j.c⁻¹*g) * segInt (q.bound j u)
    (C.along (j.x.extend g) (pull (Reidx.shift 1)
      (cov (C.liftForm A (j.x.next g).b 0) (q.F u (j.x.next g) g)))) j.v j.I = _
  simp only [State.segment,State.transport,State.front,segInt,fiber,Gr.mk_apply]
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le hv.le
  intro t ht'
  simp only [Conn.along,Gr.smul_apply,pull,push_shift_apply]
  congr 1
  symm
  exact q.diff u ⟨j.x.next g,g,_,j.hv.advance ht'.1,_,by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_insert.mp hk with rfl|hk
    · omega
    have := j.old _ hk
    omega⟩

variable [CompleteSpace A]

theorem de_sum (j : Row H) (u : U) :
    HasSum (fun g => (q.step j u g).de C) (q.row j (q.d (q.e u))) := by
  obtain ⟨hl,_,hv⟩ := q.le_bound j u
  change HasSum _ ((q.F (q.d (q.e u))).read j)
  rw [q.diff]
  refine cov_series C j.x (w := fun g => p (j.c⁻¹*g)) (f := (q.F u).transport C j.x)
    (fun g => C.along_cd (j.x.tame_extend g) ((q.smooth _ _ _).pull _))
    j.hv j.old hv ?_ (q.normal u j _ hl hv)
  intro z hz hb J hJ
  exact q.integral u ⟨j.x,j.c,z,hz,J,fun i hi => j.old _ (hJ hi)⟩ _ hl hb

def y : AddMonoid.End U := q.d*q.e + q.e*q.d + 1

theorem bend_sum (j : Row H) (u : U) :
    HasSum (fun g => p (j.c⁻¹*g) * (q.F u).curvature C (q.bound j u) j.x g j.v j.I)
      (q.row j (q.y u)) := by
  change HasSum _ (q.row j (q.d (q.e u) + q.e (q.d u) + u))
  rw [map_add,map_add]
  refine (((q.de_sum j u).add (q.ed_sum j u)).add (q.face_sum j u)).congr_fun fun g => ?_
  exact (show (q.step j u g).y C =
      (q.step j u g).de C + (q.step j u g).ed C + (q.step j u g).face by
    rw [Step.stokes,sub_add_cancel])

def paths : Paths H A U (Row H) C q.d where
  e := q.e
  y := q.y
  row := q.row
  separate := q.separate
  step := q.step
  face := q.face_sum
  de := q.de_sum
  ed := q.ed_sum
  bend := q.bend_sum

end Domain
end Bost.An.Ops

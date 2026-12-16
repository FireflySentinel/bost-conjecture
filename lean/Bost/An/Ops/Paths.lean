import Bost.An.Ops.Columns
import Bost.An.Ops.Strings
import Bost.An.Ops.Absolute
import Bost.An.Ops.Segment

/-! # Operators on step paths
`Step` records one summand of the integral for a segment. The domain
is the interval of possible positions of the new cut. Its upper endpoint
is chosen beyond the support of the input in the clock coordinate.
-/

noncomputable section
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

structure Step (H : Type) [Group H] (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  b : ℤ → H
  tame : Tame b
  last : b 1 = b 2
  g : H
  v : ℤ → ℝ
  I : Finset ℤ
  old : ∀ i ∈ I, i < 1
  B : ℝ
  bound : v 0 ≤ B
  f : (ℤ → ℝ) → Gr A
  smooth : GCD 1 f
  top : pull (Reidx.shift 1) f (Function.update v 1 B) I = 0
  weight : A →+ A

namespace Step
variable (p : Step H A) (C : Conn H)

def terminal (j : ℤ) := p.g * p.b (j+1)

def face := p.weight (seam (pull (Reidx.shift 1) p.f) p.v p.I)
def de := p.weight (cov (C.liftForm A p.b 0)
  (segInt p.B (C.along p.b (pull (Reidx.shift 1) p.f))) p.v p.I)
def ed := p.weight (segInt p.B (C.along p.b (pull (Reidx.shift 1)
  (cov (C.liftForm A p.terminal 0) p.f))) p.v p.I)
def y := p.weight (segInt p.B (C.bend p.b (pull (Reidx.shift 1) p.f)) p.v p.I)

theorem pull_cov :
    pull (Reidx.shift 1) (cov (C.liftForm A p.terminal 0) p.f) =
    cov (C.liftForm A p.b 1) (pull (Reidx.shift 1) p.f) := by
  have h : pull (Reidx.shift 1) (C.form p.terminal 0) = C.form p.b 1 := by
    simpa [terminal] using! (C.shift_compatible p.tame 1 p.g).form 0
  funext v
  rw [cov, d_pull p.smooth, pull, cov, map_add,map_mul,Conn.liftForm,
    push_mapHom,Conn.liftForm, ← h]
  rfl

theorem stokes [CompleteSpace A] : p.de C + p.ed C = p.y C - p.face := by
  rw [de,ed,face,y,p.pull_cov,← map_add,← map_sub,
    C.segment_stokes p.tame p.last (p.smooth.pull _) p.v p.bound p.old p.top]

end Step

/-- Application to a separated family of evaluations on the state space. -/
structure Paths (H : Type) [Group H] (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    (U : Type*) [AddCommGroup U] (J : Type*) (C : Conn H) (d : AddMonoid.End U) where
  e : AddMonoid.End U
  y : AddMonoid.End U
  row : J → U →+ A
  separate : ∀ x y, (∀ i, row i x = row i y) → x = y
  step : J → U → H → Step H A
  face : ∀ j u, HasSum (fun g => (step j u g).face) (row j u)
  de : ∀ j u, HasSum (fun g => (step j u g).de C) (row j (d (e u)))
  ed : ∀ j u, HasSum (fun g => (step j u g).ed C) (row j (e (d u)))
  bend : ∀ j u, HasSum (fun g => (step j u g).y C) (row j (y u))

namespace Paths
variable {J : Type*} {C : Conn H} {d : AddMonoid.End U} [CompleteSpace A]

theorem segment (p : Paths H A U J C d) : d * p.e + p.e * d = p.y - 1 := by
  ext u
  apply p.separate
  intro j
  change p.row j (d (p.e u) + p.e (d u)) = p.row j (p.y u - u)
  rw [map_add,map_sub]
  have h := (p.de j u).add (p.ed j u)
  simp_rw [Step.stokes] at h
  exact h.unique ((p.bend j u).sub (p.face j u))

def calculus (t : Clock U V) (p : Paths H A U J C t.d) :=
  t.calculus p.e p.y p.segment

theorem identities (t : Clock U V) (p : Paths H A U J C t.d)
    {ι : Type*} (φ : ι → AddMonoid.End V →+ A)
    (sep : ∀ x y, (∀ i, φ i x = φ i y) → x = y)
    (w r : AddMonoid.End V)
    (hk : ∀ i, Summable fun n => φ i ((p.calculus t).κ n))
    (hd : ∀ i, HasSum (fun n => φ i (t.D * (p.calculus t).w n + (p.calculus t).w n * t.D))
      (φ i (t.D * w + w * t.D)))
    (hs : ∀ i, HasSum (fun n => φ i ((p.calculus t).sq n)) (φ i (w * w)))
    (hr : ∀ i, HasSum (fun n => φ i ((p.calculus t).r n)) (φ i r)) :
    let s := t.D * r + w * r
    r * s = s * r ∧ s^2 = r^2 - r^3 :=
  (p.calculus t).row_identities φ sep w r hk hd hs hr

end Paths
end Bost.An.Ops

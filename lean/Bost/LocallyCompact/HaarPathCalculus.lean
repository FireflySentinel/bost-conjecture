module

public import Bost.LocallyCompact.CosetConnection

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops

variable {G : Type*} [Group G] {A B U V J : Type*}
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [MeasurableSpace B]
  [AddCommGroup U] [AddCommGroup V]

structure IntegralPaths (C : Conn G) (d : AddMonoid.End U) (μ : Measure B) where
  e : AddMonoid.End U
  y : AddMonoid.End U
  row : J → U →+ A
  separate : ∀ x y, (∀ i, row i x = row i y) → x = y
  step : J → U → B → Step G A
  int_face : ∀ j u, Integrable (fun g => (step j u g).face) μ
  int_de : ∀ j u, Integrable (fun g => (step j u g).de C) μ
  int_ed : ∀ j u, Integrable (fun g => (step j u g).ed C) μ
  int_bend : ∀ j u, Integrable (fun g => (step j u g).y C) μ
  face : ∀ j u, (∫ g, (step j u g).face ∂μ) = row j u
  de : ∀ j u, (∫ g, (step j u g).de C ∂μ) = row j (d (e u))
  ed : ∀ j u, (∫ g, (step j u g).ed C ∂μ) = row j (e (d u))
  bend : ∀ j u, (∫ g, (step j u g).y C ∂μ) = row j (y u)

namespace IntegralPaths

variable {C : Conn G} {d : AddMonoid.End U} {μ : Measure B}

theorem segment (p : IntegralPaths (A := A) (B := B) (J := J) C d μ) :
    d * p.e + p.e * d = p.y-1 := by
  ext u
  apply p.separate
  intro j
  change p.row j (d (p.e u)+p.e (d u)) = p.row j (p.y u-u)
  rw [map_add,map_sub,← p.de,← p.ed,← p.bend,← p.face,
    ← integral_add (p.int_de j u) (p.int_ed j u),← integral_sub (p.int_bend j u) (p.int_face j u)]
  exact integral_congr_ae (ae_of_all _ fun g => (p.step j u g).stokes C)

def calculus (t : Clock U V) (p : IntegralPaths (A := A) (B := B) (J := J) C t.d μ) :=
  t.calculus p.e p.y p.segment

theorem identities (t : Clock U V) (p : IntegralPaths (A := A) (B := B) (J := J) C t.d μ)
    {ι : Type*} (eval : ι → AddMonoid.End V →+ A)
    (sep : ∀ x y, (∀ i, eval i x = eval i y) → x = y)
    (w r : AddMonoid.End V)
    (hk : ∀ i, Summable fun n => eval i ((p.calculus t).κ n))
    (hd : ∀ i, HasSum (fun n => eval i (t.D * (p.calculus t).w n + (p.calculus t).w n * t.D))
      (eval i (t.D * w+w*t.D)))
    (hs : ∀ i, HasSum (fun n => eval i ((p.calculus t).sq n)) (eval i (w*w)))
    (hr : ∀ i, HasSum (fun n => eval i ((p.calculus t).r n)) (eval i r)) :
    let s := t.D*r+w*r
    r*s = s*r ∧ s^2 = r^2-r^3 :=
  (p.calculus t).row_identities eval sep w r hk hd hs hr

end IntegralPaths
end Bost.LocallyCompact

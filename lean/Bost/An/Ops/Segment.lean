import Bost.An.Ops.Clock
import Bost.An.Ops.Stokes

/-! # From integration in one duration to the operator identities -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {A U V : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [AddCommGroup U] [AddCommGroup V]

/-- One row of the one-segment formula. The duration variable j is
larger than all old indices. F is the transported input and G the
transport of its covariant derivative. The upper limit may depend
on the input and row since the clock variable has compact support. -/
structure SegmentRow (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  v : ℤ → ℝ
  I : Finset ℤ
  j : ℤ
  old : ∀ i ∈ I, i < j
  b : ℝ
  hb : 0 ≤ b
  c : (ℤ → ℝ) → ℤ → A
  noNew : c v j = 0
  constant : ∀ t, c (update v j t) = c v
  smooth : ∀ i, CD 0 fun x => c x i
  F : (ℤ → ℝ) → Gr A
  G : (ℤ → ℝ) → Gr A
  hF : GCD 1 F
  hG : GCD 0 G
  vanishes : F (update v j b) I = 0

namespace SegmentRow
variable (r : SegmentRow A)

def face := r.F (update r.v r.j 0) r.I
def de := cov (fun x => oneForm (r.c x)) (fiber r.j 0 r.b r.F) r.v r.I
def ed := fiber r.j 0 r.b r.G r.v r.I
def y := fiber r.j 0 r.b
  (fun x => r.G x - cov (fun z => oneForm (r.c z)) r.F x) r.v r.I

theorem identity : r.de + r.ed = r.y - r.face := by
  have hf : GCD 0 (cov (fun z => oneForm (r.c z)) r.F) :=
    (r.hF.d (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).add
      ((GCD.oneForm r.smooth).mul (r.hF.of_le (by norm_num)))
  have h := cov_stokes r.hF r.v r.hb r.old r.c r.noNew r.constant
  rw [r.vanishes, zero_sub] at h
  unfold de ed y face
  rw [fiber_sub r.hG hf, sub_eq_add_neg, ← h]
  abel

end SegmentRow

/-- The one-segment Stokes relation as an equality of endomorphisms. -/
theorem segment_eq {J : Type*} (row : J → U →+ A) (sep : ∀ x y, (∀ i, row i x = row i y) → x = y)
    (d e y : AddMonoid.End U)
    (rep : ∀ i u, ∃ r : SegmentRow A, row i u = r.face ∧ row i (d (e u)) = r.de ∧
      row i (e (d u)) = r.ed ∧ row i (y u) = r.y) :
    d * e + e * d = y - 1 := by
  ext u
  apply sep
  intro i
  obtain ⟨r,h₀,h₁,h₂,h₃⟩ := rep i u
  change row i (d (e u) + e (d u)) = row i (y u - u)
  rw [map_add, map_sub, h₀, h₁, h₂, h₃]
  exact r.identity

def segmentCalculus {J : Type*} (row : J → U →+ A)
    (sep : ∀ x y, (∀ i, row i x = row i y) → x = y)
    (t : Clock U V) (e y : AddMonoid.End U)
    (rep : ∀ i u, ∃ r : SegmentRow A, row i u = r.face ∧ row i (t.d (e u)) = r.de ∧
      row i (e (t.d u)) = r.ed ∧ row i (y u) = r.y) :
    Calculus (AddMonoid.End U) (AddMonoid.End V) :=
  t.calculus e y (segment_eq row sep t.d e y rep)

end Bost.An.Ops

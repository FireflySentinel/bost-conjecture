import Bost.An.Rows.LocalIntegral
import Bost.An.Ops.Relative

/-! # A common smooth domain for all finite compositions -/
noncomputable section
namespace Bost.An.Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {C : Conn H} {p : H → A} {F : State H A} {L : ℝ}

structure Admissible (p : H → A) (F : State H A) : Prop where
  smooth : SmoothState F
  support : Supported F
  corner : Corner p F
  locality : LocalState F
  faces : Faces F

namespace Admissible
variable (h : Admissible p F) (hp : Projector p) (hc : C.FinitePatterns)
include h

theorem restart : Admissible p F.restart :=
  ⟨h.smooth.restart h.support,h.support.restart,h.corner.restart,h.locality.restart h.support,
    Faces.restart h.faces h.support⟩

include hp hc

theorem diff : Admissible p (F.diff C) :=
  ⟨h.smooth.diff hc,h.support.diff C,h.corner.diff h.smooth hp C,h.locality.diff h.support C,
    Faces.diff h.faces h.smooth C⟩

theorem advance (hl : TopCut F L) : Admissible p (F.advance C p L) :=
  ⟨h.smooth.advance hc hp L,h.support.advance C p L,Corner.advance h.smooth hp hc L,
    h.locality.advance hl C p,Faces.advance h.faces h.smooth hl hc hp⟩

theorem test (hl : TopCut F L) :
    Test C p F L F.read (F.diff C).read (F.advance C p L).read where
  read _ := rfl
  smooth x c := (h.smooth.gcd x c).of_le (by simp)
  top := hl
  recent := h.locality.recent
  locality := h.locality.same
  face := Faces.seam h.faces h.support
  corner j := h.corner _ _ _ _
  diff _ := rfl
  integral j _ hB _ := hl.integral h.smooth hc hp j hB
  normal j B _ _ i _ := h.smooth.normal hc hp j.x j.c B j.v i (j.I.erase i)

theorem stable (hl : TopCut F L) : Stable C p F.read := by
  let U := {q : State H A × ℝ // Admissible p q.1 ∧ TopCut q.1 q.2}
  let step : Option Bool → U → U
    | none, u => ⟨(u.val.1.restart,3),u.property.1.restart,restart_top _⟩
    | some false, u => ⟨(u.val.1.diff C,u.val.2+1),u.property.1.diff hp hc,u.property.2.diff C⟩
    | some true, u => ⟨(u.val.1.advance C p u.val.2,u.val.2),
        u.property.1.advance hp hc u.property.2,u.property.2.advance C p⟩
  let start : U := ⟨(F,L),h,hl⟩
  refine ⟨fun w => (w.foldr step start).val.1.read,rfl,fun w => ?_⟩
  let u := w.foldr step start
  exact ⟨u.val.1,u.val.2,u.property.1.test hp hc u.property.2,u.property.1.support.reset⟩

theorem relative : ∃ f : space.relative C p, RestrictEq F.read f.val.val := by
  let u : space C p := ⟨F.restart.read,h.restart.stable hp hc (restart_top F)⟩
  exact ⟨space.eval C p u,fun j h0 hi =>
    (h.support.reset.restrict j h0 hi).trans ((space.reset_eq u).restrict j h0 hi)⟩

end Admissible
end Bost.An.Ops

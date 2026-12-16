import Bost.An.Ops.Chart
import Bost.An.Ops.Samples

/-! # Interior evaluations of the conjugated kernels -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Rows
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
variable {C : Conn H} {p : H → A}

structure Point (H : Type) where
  x : Chart H
  t : Fin x.m → ℝ
  ht : Interior t

def Point.row (i : Point H) := i.x.toRow i.t i.ht

structure Evaluation (H : Type) (W A : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedRing A] [NormedAlgebra ℝ A] where
  ev : ∀ x : Chart H, (Fin x.m → ℝ) → W →L[ℝ] A
  sep : ∀ u v, (∀ (x : Chart H) (t : Fin x.m → ℝ), Interior t → ev x t u = ev x t v) → u = v

namespace Evaluation
variable (e : Evaluation H W A) (L : WordLen H) (n ρ ζ : ℝ)

def sampling (C : Conn H) (p : H → A) :
    Sampling (Point H) (space.relative C p) W A where
  read i := {
    toFun f := space.weightedRow L n ρ ζ f i.row
    map_zero' := by change _ • (0 : A) = _; rw [smul_zero]
    map_add' f g := by
      change _ • (f.val.val i.row + g.val.val i.row) = _
      exact smul_add _ _ _ }
  eval i := e.ev i.x i.t
  sep _ _ h := e.sep _ _ fun x t ht => h ⟨x,t,ht⟩

theorem right {R S : ℕ → W →L[ℝ] W}
    (hr : (e.sampling L n ρ ζ C p).Acts (space.ops C p).rs R)
    (hs : (e.sampling L n ρ ζ C p).Acts (space.ops C p).ss S)
    (hR : Summable fun m => ‖R m‖) (hS : Summable fun m => ‖S m‖)
    (h : ∀ m x, (e.sampling L n ρ ζ C p).Regular (space.ops C p) (R m x)) :
    let r := ∑' m, R m
    let s := ∑' m, S m
    (r*s-s*r)*r = 0 ∧ (s^2-r^2+r^3)*r = 0 :=
  Sampling.right (space.ops C p) hr hs hR hS h

end Evaluation
end Bost.An.Ops

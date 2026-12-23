module

public import Bost.An.Remainder.Controls
public import Bost.An.Ops.ActsR
public import Bost.An.Ops.RightSquare
public import Bost.An.Rows.Operator

@[expose] public section

noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}
  {P : TailTerm} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}

variable {U V : ℕ → Sections H A →L[ℝ] Sections H A}

theorem Represents.identities (hR : d.Represents τ p .r U) (hS : d.Represents τ p .s V)
    (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hs : (d.data τ p).Acts (space.ops (d.conn τ) p).ss V)
    (htest : ∀ m n F, ∃ f, (d.data τ p).Matches (U m (U n F)) f) :
    let r := ∑' m, U m
    let s := ∑' m, V m
    (r*s-s*r)*r^2 = 0 ∧ (s^2-r^2+r^3)*r^2 = 0 := by
  refine Sampling.rightSquare _ (hR.actsR hp) hs hR.summable hS.summable ?_
  intro m n F
  obtain ⟨f,hf⟩ := htest m n F
  exact regular hp hs hS.summable hf

end Bost.An.Rows.Scale

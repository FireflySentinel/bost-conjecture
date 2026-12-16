import Bost.An.Ops.Interior

/-! # Integrals of the interior chart values -/
noncomputable section
open MeasureTheory Filter PowerSeries
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}

variable (d : Scale L a M N ε) (τ : I) (p : H → A)
abbrev Tests := space.relative (d.conn τ) p
def data := (evaluation H A).sampling L d.n d.ρ d.ζ (d.conn τ) p

open Classical in
def value (f : d.Tests τ p) (x : Chart H) (t : Fin x.m → ℝ) :=
  if ht : Interior t then space.weightedRow L d.n d.ρ d.ζ f (x.toRow t ht) else 0

def onTests (P : Piece) (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ) (f : d.Tests τ p) :=
  ∑' g : Fin (m+1) → H, ∑ J : ↥(choices m), ∫ u in simplex m,
    d.kernel τ P x t g J.val u • (product p g * d.value τ p f (target g J) u)

variable {d τ p}
theorem act_tests {F : Sections H A} {f : d.Tests τ p} (h : (d.data τ p).Matches F f)
    (P : Piece) (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ) :
    d.act τ p P m x t F = d.onTests τ p P m x t f := by
  apply tsum_congr
  intro g
  refine Finset.sum_congr rfl fun J _ => ?_
  apply integral_congr_ae
  filter_upwards [ae_interior m] with u hu
  dsimp only [value]
  split_ifs with hI
  swap
  · exact (hI hu).elim
  rw [show ev (target g J) u F =
    space.weightedRow L d.n d.ρ d.ζ f ((target g J).toRow u hu) from h ⟨_,_,hu⟩]

variable {T : ℕ → Sections H A →L[ℝ] Sections H A} {P : Piece}
theorem Represents.acts (h : d.Represents τ p P T)
    (q : PowerSeries (AddMonoid.End (d.Tests τ p)))
    (hq : ∀ m x t, Interior t → ∀ f, d.onTests τ p P m x t f =
      d.value τ p (PowerSeries.coeff m q f) x t) :
    (d.data τ p).Acts q T := by
  intro m F f hf i
  rcases i with ⟨x,t,ht⟩
  change ev x t (T m F) = space.weightedRow L d.n d.ρ d.ζ _ (x.toRow t ht)
  rw [h.formula m x t ht.1,act_tests hf,hq m x t ht,value,dite_eq_left ht]

end Bost.An.Rows.Scale

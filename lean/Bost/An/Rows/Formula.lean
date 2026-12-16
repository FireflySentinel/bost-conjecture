import Bost.An.Rows.Sections

/-! # The action of a homogeneous path kernel -/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}

def product (p : H → A) (g : Fin (m+1) → H) := ((List.ofFn g).map p).prod

def target (g : Fin (m+1) → H) (J : ↥(choices m)) : Chart H := ⟨m,g,J.val,J.property⟩

namespace Scale
variable (d : Scale L a M N ε) (τ : I) (p : H → A) (P : Piece)

def kernel (x : Chart H) (t : Fin x.m → ℝ) (g : Fin (m+1) → H)
    (J : Finset ℤ) (u : Fin m → ℝ) : ℝ :=
  x.entry P (d.conn τ) L d.n d.ρ d.ζ t g J u

def act (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ) (F : Sections H A) : A :=
  ∑' g : Fin (m+1) → H, ∑ J : ↥(choices m), ∫ u in simplex m,
    d.kernel τ P x t g J.val u • (product p g * ev (target g J) u F)

structure Represents (T : ℕ → Sections H A →L[ℝ] Sections H A) : Prop where
  formula : ∀ m (x : Chart H) (t : Fin x.m → ℝ), t ∈ simplex x.m → ∀ F, ev x t (T m F) = d.act τ p P m x t F
  summable : Summable fun m => ‖T m‖

end Scale
end Bost.An.Rows

import Bost.Telescope.Width
import Bost.Telescope.Loop

/-! # Restriction of a compatible family to matrices of bounded size -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]

/-- A cocone on the sequence whose step is a Bott suspension and a doubling
of the matrix size by addition of a reference block. -/
structure SeqCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X]
    (j : ℤ) (A : Type*) [AddCommGroup A] where
  value : ∀ (a : ℕ), CubeAt 𝕜 G X j a → A
  hom : ∀ (a : ℕ) {p q : CubeAt 𝕜 G X j a}, GenLoop.Homotopic p q → value a p = value a q
  join : ∀ (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : CubeAt 𝕜 G X j a),
    value a (transAt i p q) = value a p + value a q
  step : ∀ (a : ℕ) (p : CubeAt 𝕜 G X j a), value (a+1) (advance p) = value a p

namespace SeqCone
variable (c : SeqCone 𝕜 G X j A) {a : ℕ}

def small (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : A :=
  c.value a (place (fit h) p)

theorem common {p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))} {q r : CubeAt 𝕜 G X j a}
    (hq : Expands p q) (hr : Expands p r) :
    c.value a q = c.value a r := by
  rw [← c.step a q,← c.step a r]
  apply c.hom
  exact Quotient.exact (hq.suspend.equal_after_padding hr.suspend)

theorem read_small {p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))} {q : CubeAt 𝕜 G X j a}
    (h : Expands p q) (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) :
    c.small a p hp = c.value a q :=
  c.common ⟨fit hp,rfl⟩ h

theorem small_expand {p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))}
    {q : OrbitLoop 𝕜 G X κ (axis 𝕜 j (a+1))} (h : Expands p q)
    (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a))
    (hq : Fintype.card κ ≤ Fintype.card (Width 𝕜 a)) :
    c.small a p hp = c.small a q hq :=
  c.read_small (q:=place (fit hq) q) (h.trans ⟨fit hq,rfl⟩) hp

theorem small_step (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1)))
    (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a))
    (hq : Fintype.card (Next 𝕜 ι) ≤ Fintype.card (Width 𝕜 (a+1))) :
    c.small (a+1) (susp p) hq = c.small a p hp := by
  let q := place (fit hp) p
  have h : Expands p q := ⟨fit hp,rfl⟩
  have h' : Expands (susp p) (advance (j:=j) (a:=a) q) :=
    h.suspend.trans (Expands.right_block _)
  exact (c.read_small (a:=a+1) h' hq).trans (c.step a q)

end SeqCone

end Bost.Telescope

import Bost.An.Rows.MatchR

/-! # The range of two successive path operators lies in the common test space -/
noncomputable section
open scoped ENNReal unitInterval
namespace Bost.An.Rows.Scale
open Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {L : WordLen H} {a M ε : ℝ} {N : ℕ} {d : Scale L a M N ε}
  {τ : I} {p : H → A} {U : ℕ → Sections H A →L[ℝ] Sections H A}

theorem Represents.testVector_of_head (hR : d.Represents τ p .r U)
    (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hi : ∀ i, HasSum (fun g => p g * p (g⁻¹*i)) (p i)) (m : ℕ)
    {F : Sections H A} (hf : HeadInvariant F) :
    ∃ f : d.Tests τ p, (d.data τ p).Matches (U m F) f := by
  have hj := projector_of_moment d.ha hp hi
  obtain ⟨f,he⟩ := (d.stateR_admissible τ F hp hj m).relative hj (d.strong τ)
  refine ⟨f,?_⟩
  rintro ⟨x,t,ht⟩
  change ev x t (U m F) = space.weightedRow L d.n d.ρ d.ζ f (x.toRow t ht)
  rw [hR.formula m x t ht.1,d.act_state τ x ht hf hp m,
    he (x.toRow t ht) (x.v_zero t) (fun h => (lt_irrefl 0) (x.old 0 h))]
  rfl

theorem Represents.testVector (hR : d.Represents τ p .r U)
    (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hi : ∀ i, HasSum (fun g => p g * p (g⁻¹*i)) (p i))
    (m n : ℕ) (F : Sections H A) :
    ∃ f : d.Tests τ p, (d.data τ p).Matches (U m (U n F)) f :=
  hR.testVector_of_head hp hi m (hR.head n F)

end Bost.An.Rows.Scale

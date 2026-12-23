module

public import Bost.An.Rows.Scale
public import Bost.An.Conn

@[expose] public section

noncomputable section
open scoped unitInterval
namespace Bost.An.Rows
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}

def Scale.Strong (d : Scale L a M N ε) : Prop :=
  ∀ τ : I, (d.conn τ).FinitePatterns

theorem Scale.strong (d : Scale L a M N ε) : d.Strong := by
  intro τ α b s hb i
  exact (d.A.patterns b s hb i).post (fun f z => (τ : ℝ) * f z)

theorem strong_scales (L : WordLen H) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ N, ∀ ε : ℝ, 0 < ε → ∃ d : Scale L a M N ε, d.Strong := by
  obtain ⟨N,h⟩ := scales (connExists L) ha M
  exact ⟨N,fun ε hε => ⟨(h ε hε).some,(h ε hε).some.strong⟩⟩

end Bost.An.Rows

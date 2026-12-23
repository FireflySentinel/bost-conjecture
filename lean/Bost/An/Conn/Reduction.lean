module

public import Bost.An.Conn.Assembly
public import Bost.An.Conn.Coefficients

@[expose] public section

open Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {n : ℕ} {γ ζ : ℝ}

def Par.Adm.Curv (hn : p.Adm n) (ζ : ℝ) : Prop :=
  ∀ v b (s₀ : ℝ) (ss : List ℝ) (I : Finset ℤ), Tame b → Monotone v →
    (∀ s ∈ ss, s ∈ Set.Icc s₀ (s₀ + 9)) → I.card = 2 * ss.length →
    |((ss.map fun s => Gr.twoForm (hn.conn.M v b s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      (ζ * Lk n I.card) ^ I.card * Wt L n p.R v b I

theorem connExists_of_curv (hf : f.Good γ)
    (h : ∀ ζ : ℝ, 0 < ζ → ∃ p : Par L f,
      ∀ᶠ n : ℕ in atTop, ∀ hn : p.Adm n, hn.Curv ζ) : ConnExists L := by
  apply connExists_of_bounds hf
  intro ζ hζ
  obtain ⟨p,hp⟩ := h ζ hζ
  refine ⟨p,p.C,5,?_⟩
  filter_upwards [p.scale_sum,hp] with n hs hc
  intro hn
  refine ⟨fun _ _ s i hb hv => hn.beta_bound hs hb hv s i,
    fun _ _ s i hb hv => hn.a_bound hs hb hv s i,?_,?_,?_,?_,hc hn⟩
  · intro v b s i j k hb hv
    simp_rw [hn.extM_some hb]
    exact hn.extM_bound hs hb hv s (some k) (some i) j
  · intro v b s i k hb hv
    simp_rw [hn.extM_none hb]
    exact hn.extM_bound hs hb hv s (some k) none i
  · intro v b s i j hb hv
    simp_rw [hn.extM_some hb]
    exact hn.extM_bound hs hb hv s none (some i) j
  · intro v b s i hb hv
    simp_rw [hn.extM_none hb]
    exact hn.extM_bound hs hb hv s none none i

end Bost.An.Cn

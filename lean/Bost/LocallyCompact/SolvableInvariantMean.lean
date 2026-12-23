module

public import Bost.LocallyCompact.InvariantMean
public import OAI.Analysis.KadisonKastler.AbelianInvariantMean
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction

namespace Bost.Analytic.InvariantRUCMean

variable {G : Type*} [TopologicalSpace G]

section Abelian
variable [CommGroup G]

def ofCommGroup (G : Type*) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G] : InvariantRUCMean G := by
  classical
  let D := WithDiscreteTopology G
  let e₀ : D ≃ G := WithTopology.equiv G ⊥
  letI : CommGroup D := e₀.commGroup
  let e : D ≃* G := { e₀ with map_mul' := fun _ _ => rfl }
  let m := OAI.KadisonKastler.abelianScalarInvariantMean D
  let lift (f : G → ℝ) : D →ᵇ ℂ :=
    if h : ∃ C : ℝ, ∀ g, |f g| ≤ C then
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun d => (f (e d) : ℂ)) h.choose
        (fun d => by simpa only [Complex.norm_real, Real.norm_eq_abs] using h.choose_spec (e d))
    else 0
  have hLift {f : G → ℝ} (hf : BoundedRightUniform f) (d : D) : lift f d = (f (e d) : ℂ) := by
    simp only [lift, dite_eq_left hf.bounded]
    rfl
  have hadd {f k : G → ℝ} (hf : BoundedRightUniform f) (hk : BoundedRightUniform k) :
      lift (fun g => f g + k g) = lift f + lift k := by
    ext d
    simp only [hLift (hf.add hk), BoundedContinuousFunction.add_apply, hLift hf, hLift hk, Complex.ofReal_add]
  have hsmul (c : ℝ) {f : G → ℝ} (hf : BoundedRightUniform f) :
      lift (fun g => c * f g) = (c : ℂ) • lift f := by
    ext d
    simp only [hLift (hf.smul c), BoundedContinuousFunction.smul_apply, hLift hf, Complex.ofReal_mul, smul_eq_mul]
  refine { eval := fun f => (m.toCLM (lift f)).re, const := ?_, add := ?_, smul := ?_, mono := ?_, left_invariant := ?_ }
  · intro c
    have he : lift (fun _ => c) = BoundedContinuousFunction.const D (c : ℂ) :=
      BoundedContinuousFunction.ext fun d => hLift (BoundedRightUniform.const c) d
    rw [he, m.fixed, Complex.ofReal_re]
  · intro f k hf hk
    rw [hadd hf hk, map_add, Complex.add_re]
  · intro c f hf
    rw [hsmul c hf, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro f k hf hk hfk
    have hp := (m.positive (lift (fun g => k g + (-1) * f g)) fun d => by
      rw [hLift (hk.add (hf.smul (-1))), Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, by linarith [hfk (e d)]⟩).2
    rw [hadd hk (hf.smul (-1)), hsmul (-1) hf, map_add, map_smul, Complex.add_re,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
    linarith
  · intro g f hf
    have he : lift (fun x => f (g * x)) = OAI.KadisonKastler.scalarMeanTranslate (e.symm g⁻¹) (lift f) := by
      ext d
      change lift (fun x => f (g * x)) d = lift f ((e.symm g⁻¹)⁻¹ * d)
      rw [hLift (hf.translate g), hLift hf, map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv]
    rw [he, m.invariant]

end Abelian

section Solvable
universe u

private theorem map_derivedSeries_commutator (G : Type u) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n + 1) := by
  induction n with
  | zero => rw [derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype, derivedSeries_one]
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, ih]
    exact (derivedSeries_succ G (n + 1)).symm

theorem nonempty_of_derivedSeries_eq_bot (n : ℕ) :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      derivedSeries G n = ⊥ → Nonempty (InvariantRUCMean G) := by
  induction n with
  | zero =>
    intro G _ _ _ h
    have h₁ (g : G) : g = 1 := Subgroup.mem_bot.mp (h ▸ (show g ∈ derivedSeries G 0 from Subgroup.mem_top g))
    exact ⟨{ eval := fun f => f 1
             const := fun _ => rfl
             add := fun _ _ => rfl
             smul := fun _ {_} _ => rfl
             mono := fun _ _ hle => hle 1
             left_invariant := fun g _ => by simp [h₁ g] }⟩
  | succ n ih =>
    intro G _ _ _ h
    let N := commutator G
    have hN : derivedSeries N n = ⊥ := by
      apply Subgroup.map_injective (f := N.subtype) Subtype.val_injective
      rw [Subgroup.map_bot, map_derivedSeries_commutator, h]
    obtain ⟨m⟩ := ih N hN
    let : CommGroup (G ⧸ N) := inferInstanceAs (CommGroup (Abelianization G))
    exact ⟨m.extension N (ofCommGroup (G ⧸ N))⟩

theorem nonempty_of_solvable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group.IsSolvable G] : Nonempty (InvariantRUCMean G) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  exact nonempty_of_derivedSeries_eq_bot n G hn

end Solvable
end Bost.Analytic.InvariantRUCMean

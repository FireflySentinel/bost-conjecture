module

public import Bost.Spec.Chart
public import Bost.Spec.Cube
public import Bost.Spec.Structure

@[expose] public section

noncomputable section
open scoped unitInterval Topology.Homotopy

namespace Bost.CoefficientAssembly

open Spec ContinuousMap

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]

def bottInput (j : ℤ) (a : ℕ) : ∀ n, C((axis 𝕜 j (a + n + 1) → I), (axis 𝕜 j (a + 1) → I))
  | 0 => ContinuousMap.id _
  | n + 1 => (bottInput j a n).comp
    ⟨fun x i => x (.inl i), continuous_pi fun _ => continuous_apply _⟩

def bottCoordinates (j : ℤ) (a : ℕ) :
    ∀ n, C((axis 𝕜 j (a + n + 1) → I), (Fin n → B 𝕜 → I))
  | 0 => ContinuousMap.const _ (fun k => k.elim0)
  | n + 1 =>
    ⟨fun x => Fin.lastCases (fun i => x (.inr i))
      (fun k => bottCoordinates j a n (fun i => x (.inl i)) k), by
      apply continuous_pi
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa only [Fin.lastCases_last] using
          (continuous_pi fun i : B 𝕜 => continuous_apply (Sum.inr i) :
            Continuous fun x : axis 𝕜 j (a + (n + 1) + 1) → I => fun i : B 𝕜 => x (.inr i))
      · intro k
        have h : Continuous fun x : axis 𝕜 j (a + (n + 1) + 1) → I =>
            fun i : axis 𝕜 j (a + n + 1) => x (.inl i) :=
          continuous_pi fun i => continuous_apply (Sum.inl i)
        simp only [Fin.lastCases_castSucc]
        exact (continuous_apply k).comp ((bottCoordinates j a n).continuous.comp h)⟩

def bottParameters (j : ℤ) (a n : ℕ) (ρ : ℝ) :
    C((axis 𝕜 j (a + n + 1) → I), (Fin n → BR 𝕜)) :=
  ⟨fun x k => coord 𝕜 (expand ρ (bottCoordinates j a n x k)), continuous_pi fun k =>
    (coord 𝕜).continuous.comp (cont_expand continuous_const
      ((continuous_apply k).comp (bottCoordinates j a n).continuous))⟩

@[simp] theorem bottInput_succ (j : ℤ) (a n : ℕ) (x : axis 𝕜 j (a + (n + 1) + 1) → I) :
    bottInput j a (n + 1) x = bottInput j a n (fun i => x (.inl i)) := rfl

@[simp] theorem bottParameters_castSucc (j : ℤ) (a n : ℕ) (ρ : ℝ)
    (x : axis 𝕜 j (a + (n + 1) + 1) → I) (k : Fin n) :
    bottParameters j a (n + 1) ρ x k.castSucc = bottParameters j a n ρ (fun i => x (.inl i)) k := by
  change coord 𝕜 (expand ρ (Fin.lastCases (fun i => x (.inr i))
    (fun k => bottCoordinates j a n (fun i => x (.inl i)) k) k.castSucc)) = _
  rw [Fin.lastCases_castSucc]
  rfl

@[simp] theorem bottParameters_last (j : ℤ) (a n : ℕ) (ρ : ℝ)
    (x : axis 𝕜 j (a + (n + 1) + 1) → I) :
    bottParameters j a (n + 1) ρ x (Fin.last n) = coord 𝕜 (expand ρ (fun i => x (.inr i))) := by
  change coord 𝕜 (expand ρ (Fin.lastCases (fun i => x (.inr i))
    (fun k => bottCoordinates j a n (fun i => x (.inl i)) k) (Fin.last n))) = _
  rw [Fin.lastCases_last]

theorem bottCoordinates_boundary (j : ℤ) (a n : ℕ) {x : axis 𝕜 j (a + n + 1) → I}
    (hx : x ∈ Cube.boundary _) :
    bottInput j a n x ∈ Cube.boundary _ ∨ ∃ k, bottCoordinates j a n x k ∈ Cube.boundary _ := by
  induction n with
  | zero => exact Or.inl hx
  | succ n ih =>
    obtain ⟨i, hi⟩ := hx
    rcases i with i | i
    · rcases ih (x := fun i => x (.inl i)) ⟨i, hi⟩ with h | ⟨k, hk⟩
      · exact Or.inl h
      · refine Or.inr ⟨k.castSucc, ?_⟩
        change Fin.lastCases (fun i => x (.inr i))
          (fun k => bottCoordinates j a n (fun i => x (.inl i)) k) k.castSucc ∈ Cube.boundary _
        rw [Fin.lastCases_castSucc]
        exact hk
    · refine Or.inr ⟨Fin.last n, ?_⟩
      change Fin.lastCases (fun i => x (.inr i))
          (fun k => bottCoordinates j a n (fun i => x (.inl i)) k) (Fin.last n) ∈ Cube.boundary _
      rw [Fin.lastCases_last]
      exact ⟨i, hi⟩

private theorem norm_le_coord_norm (v : Euclid (B 𝕜)) : ‖v‖ ≤ ‖coord 𝕜 v‖ := by
  change ‖v‖ ≤ ‖(2 : ℝ) • ((fun i => v (.inl i)), v (.inr ()))‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), Prod.norm_def]
  have he : ‖v‖ ≤ max ‖fun i => v (.inl i)‖ ‖v (.inr ())‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    rintro (i | ⟨⟩)
    · exact (norm_le_pi_norm (fun i => v (.inl i)) i).trans (le_max_left _ _)
    · exact le_max_right _ _
  exact he.trans (le_mul_of_one_le_left (le_trans (norm_nonneg _) (le_max_left _ _)) (by norm_num))

theorem bottParameters_boundary (j : ℤ) (a n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x : axis 𝕜 j (a + n + 1) → I} (hx : x ∈ Cube.boundary _) :
    bottInput j a n x ∈ Cube.boundary _ ∨ ∃ k, ρ ≤ ‖bottParameters j a n ρ x k‖ := by
  rcases bottCoordinates_boundary j a n hx with h | ⟨k, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, (expand_boundary hρ hk).trans (norm_le_coord_norm _)⟩

end Bost.CoefficientAssembly

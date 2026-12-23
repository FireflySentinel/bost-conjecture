module

public import Bost.Analytic.DenseSandwichInverse
public import Bost.LocallyCompact.HaarCompactMatrixPower

@[expose] public section

noncomputable section
open Set
open scoped Matrix.Norms.Operator

namespace Bost.Analytic


variable {𝕜 : Type} [RCLike 𝕜] {A D ι : Type*} [NormedRing A] [NormedRing D]
    [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D] [Fintype ι] [DecidableEq ι]

def matrixAlgebraMap (f : A →ₐ[𝕜] D) : Matrix ι ι A →ₐ[𝕜] Matrix ι ι D where
  toRingHom := f.toRingHom.mapMatrix
  commutes' c := by
    ext i j
    change f (algebraMap 𝕜 (Matrix ι ι A) c i j) = algebraMap 𝕜 (Matrix ι ι D) c i j
    simp only [Matrix.algebraMap_matrix_apply]
    split <;> simp

theorem matrixAlgebraMap_apply (f : A →ₐ[𝕜] D) (x : Matrix ι ι A) (i j : ι) :
    matrixAlgebraMap f x i j = f (x i j) := rfl

theorem continuous_matrixAlgebraMap (f : A →ₐ[𝕜] D) (hf : Continuous f) :
    Continuous (matrixAlgebraMap (ι := ι) f) :=
  continuous_matrix (fun i j => hf.comp (continuous_apply_apply i j))

omit [Fintype ι] [DecidableEq ι] in
theorem mem_closure_of_matrix_entries {S : Set A} {x : Matrix ι ι A}
    (h : ∀ i j, x i j ∈ closure S) : x ∈ closure {y : Matrix ι ι A | ∀ i j, y i j ∈ S} := by
  have hset : {y : Matrix ι ι A | ∀ i j, y i j ∈ S} =
      univ.pi (fun _ : ι => univ.pi (fun _ : ι => S)) := by
    ext y
    change (∀ i j, y i j ∈ S) ↔ ∀ i ∈ (univ : Set ι), ∀ j ∈ (univ : Set ι), y i j ∈ S
    simp only [mem_univ, true_implies]
  rw [hset]
  exact mem_closure_pi.mpr (fun i _ => mem_closure_pi.mpr (fun j _ => h i j))

theorem exists_norm_matrix_sandwich_le (f : A →ₐ[𝕜] D) (u v : Matrix ι ι A)
    (h : ∀ i j k l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u i j * (x * v k l)‖ ≤ C * ‖f x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u * (x * v)‖ ≤ C * ‖matrixAlgebraMap f x‖ := by
  choose C hC hB using h
  let c := ∑ w : ι × ι × ι × ι, C w.1 w.2.1 w.2.2.1 w.2.2.2
  have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ => hC _ _ _ _)
  have hCc (i j k l : ι) : C i j k l ≤ c :=
    Finset.single_le_sum (f := fun w : ι × ι × ι × ι => C w.1 w.2.1 w.2.2.1 w.2.2.2)
      (fun w _ => hC w.1 w.2.1 w.2.2.1 w.2.2.2) (Finset.mem_univ (i, j, k, l))
  let b := (Fintype.card ι : ℝ)
  refine ⟨b ^ 3 * c, by positivity, fun x => ?_⟩
  have hentry (i j : ι) : ‖(u * (x * v)) i j‖ ≤ b ^ 2 * (c * ‖matrixAlgebraMap f x‖) := by
    have he : (u * (x * v)) i j = ∑ k, ∑ l, u i k * (x k l * v l j) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply, Finset.mul_sum]
    rw [he]
    calc
      _ ≤ ∑ k : ι, ∑ l : ι, ‖u i k * (x k l * v l j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => norm_sum_le _ _))
      _ ≤ ∑ _ : ι, ∑ _ : ι, c * ‖matrixAlgebraMap f x‖ := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        exact (hB i k l j (x k l)).trans (mul_le_mul (hCc i k l j)
          (LocallyCompact.norm_matrix_entry_le_operator (matrixAlgebraMap f x) k l)
          (norm_nonneg _) hc)
      _ = _ := by simp [b]; ring
  calc
    _ ≤ b * (b ^ 2 * (c * ‖matrixAlgebraMap f x‖)) :=
      LocallyCompact.norm_matrix_le_of_entry_le_operator _ _ (by positivity) hentry
    _ = _ := by ring

end Bost.Analytic

module

public import Bost.CoefficientAssembly.TransportCategory

@[expose] public section

noncomputable section
open scoped Classical Topology
open Matrix Function

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {J : Type*} [Fintype J] {κ : J → Type*} [∀ j, Fintype (κ j)]

structure ProjectionGluing (κ : J → Type*) (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A]
    [∀ j, Fintype (κ j)] where
  weight : J → 𝕜
  sum_weight_sq : ∑ i, weight i ^ 2 = 1
  arrow : ∀ i j, Matrix (κ i) (κ j) A
  compose : ∀ {i j k}, weight i ≠ 0 → weight j ≠ 0 → weight k ≠ 0 → arrow i j * arrow j k = arrow i k

namespace ProjectionGluing

variable (P : ProjectionGluing (𝕜 := 𝕜) κ A)

def glued : Matrix (Σ i, κ i) (Σ i, κ i) A := fun i j =>
  (P.weight i.1 * P.weight j.1) • P.arrow i.1 j.1 i.2 j.2

def column (a : J) : Matrix (Σ i, κ i) (κ a) A := fun i j => P.weight i.1 • P.arrow i.1 a i.2 j

def row (a : J) : Matrix (κ a) (Σ i, κ i) A := fun i j => P.weight j.1 • P.arrow a j.1 i j.2

private theorem smul_mul_smul' (r s : 𝕜) (x y : A) : (r • x) * (s • y) = (r * s) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem column_row (a : J) (ha : P.weight a ≠ 0) : P.column a * P.row a = P.glued := by
  ext i j
  rcases i with ⟨i, x⟩
  rcases j with ⟨j, y⟩
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, column, row, glued, hi]
  by_cases hj : P.weight j = 0
  · simp [Matrix.mul_apply, column, row, glued, hj]
  have he := congrFun (congrFun (P.compose hi ha hj) x) y
  rw [Matrix.mul_apply] at he
  simp only [Matrix.mul_apply, column, row, glued, smul_mul_smul', ← Finset.smul_sum, he]

theorem row_column (a : J) (ha : P.weight a ≠ 0) : P.row a * P.column a = P.arrow a a := by
  ext x y
  simp only [Matrix.mul_apply, row, column, Fintype.sum_sigma, smul_mul_smul', ← Finset.smul_sum]
  have hs (i : J) :
      (P.weight i * P.weight i) • (∑ z : κ i, P.arrow a i x z * P.arrow i a z y) =
        (P.weight i ^ 2) • P.arrow a a x y := by
    rw [pow_two]
    by_cases hi : P.weight i = 0
    · simp [hi]
    · exact congrArg ((P.weight i * P.weight i) • ·) (congrFun (congrFun (P.compose ha hi ha) x) y)
  simp only [hs, ← Finset.sum_smul, P.sum_weight_sq, one_smul]

theorem column_local (a : J) (ha : P.weight a ≠ 0) : P.column a * P.arrow a a = P.column a := by
  ext i j
  rcases i with ⟨i, x⟩
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, column, hi]
  have he := congrFun (congrFun (P.compose hi ha ha) x) j
  simp only [Matrix.mul_apply, column, smul_mul_assoc, ← Finset.smul_sum] at he ⊢
  rw [he]

theorem local_row (a : J) (ha : P.weight a ≠ 0) : P.arrow a a * P.row a = P.row a := by
  ext i j
  rcases j with ⟨j, y⟩
  by_cases hj : P.weight j = 0
  · simp [Matrix.mul_apply, row, hj]
  have he := congrFun (congrFun (P.compose ha ha hj) i) y
  simp only [Matrix.mul_apply, row, mul_smul_comm, ← Finset.smul_sum] at he ⊢
  rw [he]

theorem glued_idempotent : P.glued * P.glued = P.glued := by
  obtain ⟨i, hi⟩ : ∃ i, P.weight i ≠ 0 := by
    by_contra! h
    have he := P.sum_weight_sq
    simp [h] at he
  rw [← P.column_row i hi, Matrix.mul_assoc, ← Matrix.mul_assoc (P.row i), P.row_column i hi,
    ← Matrix.mul_assoc, P.column_local i hi]

theorem column_corner (a : J) (ha : P.weight a ≠ 0) :
    P.glued * P.column a * P.arrow a a = P.column a := by
  rw [← P.column_row a ha, Matrix.mul_assoc (P.column a), P.row_column a ha, P.column_local a ha,
    P.column_local a ha]

theorem row_corner (a : J) (ha : P.weight a ≠ 0) :
    P.arrow a a * P.row a * P.glued = P.row a := by
  rw [P.local_row a ha, ← P.column_row a ha, ← Matrix.mul_assoc, P.row_column a ha, P.local_row a ha]

theorem continuous_glued {Z : Type*} [TopologicalSpace Z] {f : Z → ProjectionGluing (𝕜 := 𝕜) κ A}
    (hw : ∀ i, Continuous fun z => (f z).weight i)
    (hA : ∀ i j, Continuous fun z => (f z).arrow i j) : Continuous fun z => (f z).glued :=
  continuous_matrix fun i j => ((hw i.1).mul (hw j.1)).smul ((hA i.1 j.1).matrix_elem i.2 j.2)

theorem continuous_glued_of_overlaps {Z : Type*} [TopologicalSpace Z]
    {f : Z → ProjectionGluing (𝕜 := 𝕜) κ A} (U : J → Set Z) (hU : ∀ i, IsOpen (U i))
    (hw : ∀ i, Continuous fun z => (f z).weight i)
    (hs : ∀ i, tsupport (fun z => (f z).weight i) ⊆ U i)
    (hA : ∀ i j, ContinuousOn (fun z => (f z).arrow i j) (U i ∩ U j)) :
    Continuous fun z => (f z).glued := by
  refine continuous_matrix fun ⟨i, x⟩ ⟨j, y⟩ => continuous_iff_continuousAt.mpr fun z => ?_
  change ContinuousAt (fun w => ((f w).weight i * (f w).weight j) • (f w).arrow i j x y) z
  by_cases hi : z ∈ U i
  · by_cases hj : z ∈ U j
    · have hn : U i ∩ U j ∈ 𝓝 z := ((hU i).inter (hU j)).mem_nhds ⟨hi, hj⟩
      have hc := ((hA i j) z ⟨hi, hj⟩).continuousAt hn
      have hxy : Continuous fun m : Matrix (κ i) (κ j) A => m x y :=
        (continuous_apply y).comp (continuous_apply x)
      exact (((hw i).mul (hw j)).continuousAt).smul (hxy.continuousAt.comp hc)
    · have hsj : z ∉ tsupport (fun w => (f w).weight j) := fun h => hj (hs j h)
      refine (continuousAt_const (y := (0 : A))).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hsj] with w h
      have he : (f w).weight j = 0 := not_ne_iff.mp (fun hn => h (subset_tsupport _ hn))
      simp [he]
  · have hsi : z ∉ tsupport (fun w => (f w).weight i) := fun h => hi (hs i h)
    refine (continuousAt_const (y := (0 : A))).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hsi] with w h
    have he : (f w).weight i = 0 := not_ne_iff.mp (fun hn => h (subset_tsupport _ hn))
    simp [he]

variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  {α : IsometricAction 𝕜 G R} {X : Type*} [MulAction G X]

theorem glued_matches (P : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α))
    (z : ∀ i, κ i → X)
    (hz : ∀ i j, P.weight i ≠ 0 → P.weight j ≠ 0 →
      ∀ a b g, P.arrow i j a b g ≠ 0 → z i a = g • z j b) :
    ∀ (a b : Σ i, κ i) g, P.glued a b g ≠ 0 → z a.1 a.2 = g • z b.1 b.2 := by
  rintro ⟨i, a⟩ ⟨j, b⟩ g h
  change ((P.weight i * P.weight j) • P.arrow i j a b) g ≠ 0 at h
  rw [CrossedProduct.smul_apply] at h
  exact hz i j (fun hi => h (by simp [hi])) (fun hj => h (by simp [hj])) a b g
    (fun hz => h (by rw [hz, smul_zero]))

theorem column_matches (P : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α)) (a : J)
    (ha : P.weight a ≠ 0) (z : ∀ i, κ i → X)
    (hz : ∀ i j, P.weight i ≠ 0 → P.weight j ≠ 0 →
      ∀ x y g, P.arrow i j x y g ≠ 0 → z i x = g • z j y) :
    ∀ (i : Σ j, κ j) j g, P.column a i j g ≠ 0 → z i.1 i.2 = g • z a j := by
  rintro ⟨i, x⟩ y g h
  change (P.weight i • P.arrow i a x y) g ≠ 0 at h
  rw [CrossedProduct.smul_apply] at h
  exact hz i a (fun hi => h (by simp [hi])) ha x y g (fun hz => h (by rw [hz, smul_zero]))

theorem row_matches (P : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α)) (a : J)
    (ha : P.weight a ≠ 0) (z : ∀ i, κ i → X)
    (hz : ∀ i j, P.weight i ≠ 0 → P.weight j ≠ 0 →
      ∀ x y g, P.arrow i j x y g ≠ 0 → z i x = g • z j y) :
    ∀ i (j : Σ k, κ k) g, P.row a i j g ≠ 0 → z a i = g • z j.1 j.2 := by
  rintro x ⟨j, y⟩ g h
  change (P.weight j • P.arrow a j x y) g ≠ 0 at h
  rw [CrossedProduct.smul_apply] at h
  exact hz a j ha (fun hj => h (by simp [hj])) x y g (fun hz => h (by rw [hz, smul_zero]))

end ProjectionGluing
end Bost.CoefficientAssembly

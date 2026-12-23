module

public import Bost.CoefficientAssembly.GroupoidGluing

@[expose] public section

noncomputable section
open scoped Classical Topology
open Matrix Function

namespace Bost.CoefficientAssembly.ProjectionGluing

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {J : Type*} [Fintype J] {κ : J → Type*} [∀ j, Fintype (κ j)] {L : Type*}
  (P : ProjectionGluing (𝕜 := 𝕜) κ A)

def columnAlong (v : ∀ i, Matrix (κ i) L A) : Matrix (Σ i, κ i) L A :=
  fun i j => P.weight i.1 • v i.1 i.2 j

def rowAlong (w : ∀ i, Matrix L (κ i) A) : Matrix L (Σ i, κ i) A :=
  fun i j => P.weight j.1 • w j.1 i j.2

private theorem smul_mul_smul' (r s : 𝕜) (x y : A) : (r • x) * (s • y) = (r * s) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem columnAlong_rowAlong [Fintype L] (v : ∀ i, Matrix (κ i) L A)
    (w : ∀ i, Matrix L (κ i) A)
    (h : ∀ i j, P.weight i ≠ 0 → P.weight j ≠ 0 → v i * w j = P.arrow i j) :
    P.columnAlong v * P.rowAlong w = P.glued := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, columnAlong, rowAlong, glued, hi]
  by_cases hj : P.weight j = 0
  · simp [Matrix.mul_apply, columnAlong, rowAlong, glued, hj]
  have he := congrFun (congrFun (h i j hi hj) a) b
  rw [Matrix.mul_apply] at he
  simp only [Matrix.mul_apply, columnAlong, rowAlong, glued, smul_mul_smul', ← Finset.smul_sum, he]

theorem rowAlong_columnAlong (q : Matrix L L A) (v : ∀ i, Matrix (κ i) L A)
    (w : ∀ i, Matrix L (κ i) A) (h : ∀ i, P.weight i ≠ 0 → w i * v i = q) :
    P.rowAlong w * P.columnAlong v = q := by
  ext a b
  simp only [Matrix.mul_apply, columnAlong, rowAlong, Fintype.sum_sigma, smul_mul_smul', ← Finset.smul_sum]
  have hs (i : J) :
      (P.weight i * P.weight i) • (∑ j : κ i, w i a j * v i j b) = (P.weight i ^ 2) • q a b := by
    rw [pow_two]
    by_cases hi : P.weight i = 0
    · simp [hi]
    · exact congrArg ((P.weight i * P.weight i) • ·) (congrFun (congrFun (h i hi) a) b)
  simp only [hs, ← Finset.sum_smul, P.sum_weight_sq, one_smul]

theorem columnAlong_local [Fintype L] (q : Matrix L L A)
    (v : ∀ i, Matrix (κ i) L A) (h : ∀ i, P.weight i ≠ 0 → v i * q = v i) :
    P.columnAlong v * q = P.columnAlong v := by
  ext ⟨i, a⟩ b
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, columnAlong, hi]
  have he := congrFun (congrFun (h i hi) a) b
  simp only [Matrix.mul_apply, columnAlong, smul_mul_assoc, ← Finset.smul_sum] at he ⊢
  rw [he]

theorem columnAlong_comp {K : Type*} [Fintype L] (q : Matrix L K A)
    (v : ∀ i, Matrix (κ i) L A) (w : ∀ i, Matrix (κ i) K A)
    (h : ∀ i, P.weight i ≠ 0 → v i * q = w i) :
    P.columnAlong v * q = P.columnAlong w := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, columnAlong, hi]
  have he := congrFun (congrFun (h i hi) a) b
  simp only [Matrix.mul_apply, columnAlong, smul_mul_assoc, ← Finset.smul_sum] at he ⊢
  rw [he]

theorem local_rowAlong [Fintype L] (q : Matrix L L A)
    (w : ∀ i, Matrix L (κ i) A) (h : ∀ i, P.weight i ≠ 0 → q * w i = w i) :
    q * P.rowAlong w = P.rowAlong w := by
  ext a ⟨i, b⟩
  by_cases hi : P.weight i = 0
  · simp [Matrix.mul_apply, rowAlong, hi]
  have he := congrFun (congrFun (h i hi) a) b
  simp only [Matrix.mul_apply, rowAlong, mul_smul_comm, ← Finset.smul_sum] at he ⊢
  rw [he]

private theorem continuous_weighted {Z : Type*} [TopologicalSpace Z] {U : Set Z} (hU : IsOpen U)
    {c : Z → 𝕜} {v : Z → A} (hc : Continuous c) (hs : tsupport c ⊆ U) (hv : ContinuousOn v U) :
    Continuous fun z => c z • v z := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact hc.continuousAt.smul ((hv z hz).continuousAt (hU.mem_nhds hz))
  · have hn : z ∉ tsupport c := fun h => hz (hs h)
    refine (continuousAt_const (y := (0 : A))).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with w hw
    have he : c w = 0 := not_ne_iff.mp (fun h => hw (subset_tsupport _ h))
    simp [he]

theorem continuous_columnAlong {Z : Type*} [TopologicalSpace Z]
    {f : Z → ProjectionGluing (𝕜 := 𝕜) κ A} {v : ∀ i, Z → Matrix (κ i) L A}
    (U : J → Set Z) (hU : ∀ i, IsOpen (U i)) (hw : ∀ i, Continuous fun z => (f z).weight i)
    (hs : ∀ i, tsupport (fun z => (f z).weight i) ⊆ U i) (hv : ∀ i, ContinuousOn (v i) (U i)) :
    Continuous fun z => (f z).columnAlong (fun i => v i z) := by
  refine continuous_matrix fun ⟨i, a⟩ b => continuous_weighted (hU i) (hw i) (hs i) ?_
  exact ((continuous_apply b).comp (continuous_apply a)).comp_continuousOn (hv i)

theorem continuous_rowAlong {Z : Type*} [TopologicalSpace Z]
    {f : Z → ProjectionGluing (𝕜 := 𝕜) κ A} {w : ∀ i, Z → Matrix L (κ i) A}
    (U : J → Set Z) (hU : ∀ i, IsOpen (U i)) (hw : ∀ i, Continuous fun z => (f z).weight i)
    (hs : ∀ i, tsupport (fun z => (f z).weight i) ⊆ U i) (hv : ∀ i, ContinuousOn (w i) (U i)) :
    Continuous fun z => (f z).rowAlong (fun i => w i z) := by
  refine continuous_matrix fun a ⟨i, b⟩ => continuous_weighted (hU i) (hw i) (hs i) ?_
  exact ((continuous_apply b).comp (continuous_apply a)).comp_continuousOn (hv i)

variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  {α : IsometricAction 𝕜 G R} {X : Type*} [MulAction G X]

theorem columnAlong_matches (P : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α))
    (v : ∀ i, Matrix (κ i) L (CrossedProduct α)) (z : ∀ i, κ i → X) (y : L → X)
    (h : ∀ i, P.weight i ≠ 0 → ∀ a b g, v i a b g ≠ 0 → z i a = g • y b) :
    ∀ (i : Σ j, κ j) j g, P.columnAlong v i j g ≠ 0 → z i.1 i.2 = g • y j := by
  rintro ⟨i, a⟩ b g hn
  change (P.weight i • v i a b) g ≠ 0 at hn
  rw [CrossedProduct.smul_apply] at hn
  exact h i (fun hi => hn (by simp [hi])) a b g (fun he => hn (by simp [he]))

theorem rowAlong_matches (P : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α))
    (w : ∀ i, Matrix L (κ i) (CrossedProduct α)) (z : ∀ i, κ i → X) (y : L → X)
    (h : ∀ i, P.weight i ≠ 0 → ∀ a b g, w i a b g ≠ 0 → y a = g • z i b) :
    ∀ i (j : Σ k, κ k) g, P.rowAlong w i j g ≠ 0 → y i = g • z j.1 j.2 := by
  rintro a ⟨i, b⟩ g hn
  change (P.weight i • w i a b) g ≠ 0 at hn
  rw [CrossedProduct.smul_apply] at hn
  exact h i (fun hi => hn (by simp [hi])) a b g (fun he => hn (by simp [he]))

end Bost.CoefficientAssembly.ProjectionGluing

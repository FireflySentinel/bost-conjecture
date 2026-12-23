module

public import Bost.CoefficientAssembly.TransportIdempotents

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A X : Type*} [Group G] [MulAction G X]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {α : IsometricAction 𝕜 G A} {ι κ υ : Type}

def orbitClass (x : X) : MulAction.orbitRel.Quotient G X := Quotient.mk _ x

variable {x : ι → X} {y : κ → X} {z : υ → X}

theorem MatchesPositions.zero_of_orbitClass_ne {m : Matrix ι κ (CrossedProduct α)}
    (hm : MatchesPositions x y m) {i : ι} {j : κ}
    (h : orbitClass (G := G) (x i) ≠ orbitClass (G := G) (y j)) : m i j = 0 := by
  apply CrossedProduct.ext
  intro g
  rw [zero_apply]
  by_contra hn
  exact h (Quotient.sound (show x i ∈ MulAction.orbit G (y j) from ⟨g, (hm i j g hn).symm⟩))

abbrev OrbitFiber (x : ι → X) (o : MulAction.orbitRel.Quotient G X) :=
  {i : ι // orbitClass (G := G) (x i) = o}

def orbitBlock (x : ι → X) (y : κ → X) (o : MulAction.orbitRel.Quotient G X)
    (m : Matrix ι κ (CrossedProduct α)) : Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α) :=
  m.submatrix Subtype.val Subtype.val

theorem matches_orbitBlock {m : Matrix ι κ (CrossedProduct α)}
    (hm : MatchesPositions x y m) (o : MulAction.orbitRel.Quotient G X) :
    MatchesPositions (x ∘ Subtype.val) (y ∘ Subtype.val) (orbitBlock x y o m) :=
  fun i j g hg => hm i.val j.val g hg

theorem orbitBlock_mul [Fintype κ] {m : Matrix ι κ (CrossedProduct α)}
    {p : Matrix κ υ (CrossedProduct α)} (hm : MatchesPositions x y m)
    (o : MulAction.orbitRel.Quotient G X) :
    orbitBlock x y o m * orbitBlock y z o p = orbitBlock x z o (m * p) := by
  ext i k : 1
  simp only [Matrix.mul_apply, orbitBlock, Matrix.submatrix_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : κ => orbitClass (G := G) (y j) = o)
    (fun j => by simp) (fun j => m i.val j * p j k.val)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hnj
  have hne : orbitClass (G := G) (x i.val) ≠ orbitClass (G := G) (y j) := by
    intro he
    exact hnj (Finset.mem_filter.mpr ⟨hj, he.symm.trans i.property⟩)
  rw [hm.zero_of_orbitClass_ne hne, zero_mul]

theorem orbitBlock_idempotent [Fintype ι] {m : Matrix ι ι (CrossedProduct α)}
    (hm : MatchesPositions x x m) (hp : m * m = m) (o : MulAction.orbitRel.Quotient G X) :
    orbitBlock x x o m * orbitBlock x x o m = orbitBlock x x o m := by
  rw [orbitBlock_mul hm, hp]

def joinOrbitBlocks (x : ι → X) (y : κ → X)
    (m : ∀ o : MulAction.orbitRel.Quotient G X, Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α)) :
    Matrix ι κ (CrossedProduct α) := fun i j =>
  if h : orbitClass (G := G) (y j) = orbitClass (G := G) (x i) then
    m _ ⟨i, rfl⟩ ⟨j, h⟩ else 0

theorem joinOrbitBlocks_matches
    (m : ∀ o : MulAction.orbitRel.Quotient G X, Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α))
    (hm : ∀ o, MatchesPositions (x ∘ Subtype.val) (y ∘ Subtype.val) (m o)) :
    MatchesPositions x y (joinOrbitBlocks x y m) := by
  intro i j g h
  by_cases he : orbitClass (G := G) (y j) = orbitClass (G := G) (x i)
  · exact hm _ ⟨i, rfl⟩ ⟨j, he⟩ g (by simpa [joinOrbitBlocks, he] using h)
  · exact (h (by simp [joinOrbitBlocks, he, zero_apply])).elim

@[simp] theorem joinOrbitBlocks_orbitBlock {m : Matrix ι κ (CrossedProduct α)}
    (hm : MatchesPositions x y m) : joinOrbitBlocks x y (fun o => orbitBlock x y o m) = m := by
  ext i j : 1
  by_cases he : orbitClass (G := G) (y j) = orbitClass (G := G) (x i)
  · simp [joinOrbitBlocks, orbitBlock, he]
  · simp [joinOrbitBlocks, he, hm.zero_of_orbitClass_ne (Ne.symm he)]

@[simp] theorem orbitBlock_joinOrbitBlocks
    (m : ∀ o : MulAction.orbitRel.Quotient G X, Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α)) (o : MulAction.orbitRel.Quotient G X) :
    orbitBlock x y o (joinOrbitBlocks x y m) = m o := by
  ext ⟨i, hi⟩ ⟨j, hj⟩ : 1
  subst o
  simp [orbitBlock, joinOrbitBlocks, hj]

def transportOrbitBlocksEquiv (x : ι → X) (y : κ → X) :
    {m : Matrix ι κ (CrossedProduct α) // MatchesPositions x y m} ≃
      (∀ o : MulAction.orbitRel.Quotient G X, {m : Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α) //
        MatchesPositions (x ∘ Subtype.val) (y ∘ Subtype.val) m}) where
  toFun m o := ⟨orbitBlock x y o m.val, matches_orbitBlock m.property o⟩
  invFun m := ⟨joinOrbitBlocks x y (fun o => (m o).val), joinOrbitBlocks_matches _ (fun o => (m o).property)⟩
  left_inv m := Subtype.ext (joinOrbitBlocks_orbitBlock m.property)
  right_inv m := funext fun o => Subtype.ext (orbitBlock_joinOrbitBlocks (fun t => (m t).val) o)

theorem orbitBlock_inverse [Fintype ι] [Fintype κ]
    {u : Matrix ι κ (CrossedProduct α)} {v : Matrix κ ι (CrossedProduct α)}
    {p : Matrix ι ι (CrossedProduct α)} {q : Matrix κ κ (CrossedProduct α)}
    (hu : MatchesPositions x y u) (hv : MatchesPositions y x v)
    (huv : u * v = p) (hvu : v * u = q) (o : MulAction.orbitRel.Quotient G X) :
    orbitBlock x y o u * orbitBlock y x o v = orbitBlock x x o p ∧
      orbitBlock y x o v * orbitBlock x y o u = orbitBlock y y o q := by
  constructor
  · rw [orbitBlock_mul hu, huv]
  · rw [orbitBlock_mul hv, hvu]

def transportOrbitBlocksHomeomorph (x : ι → X) (y : κ → X) :
    {m : Matrix ι κ (CrossedProduct α) // MatchesPositions x y m} ≃ₜ
      (∀ o : MulAction.orbitRel.Quotient G X, {m : Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α) //
        MatchesPositions (x ∘ Subtype.val) (y ∘ Subtype.val) m}) where
  toEquiv := transportOrbitBlocksEquiv x y
  continuous_toFun := continuous_pi fun _ =>
    (continuous_subtype_val.matrix_submatrix _ _).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    let M := ∀ o : MulAction.orbitRel.Quotient G X,
      {m : Matrix (OrbitFiber x o) (OrbitFiber y o) (CrossedProduct α) //
        MatchesPositions (x ∘ Subtype.val) (y ∘ Subtype.val) m}
    change Continuous fun (m : M) => joinOrbitBlocks x y (fun o => (m o).val) i j
    by_cases h : orbitClass (G := G) (y j) = orbitClass (G := G) (x i)
    · simp only [joinOrbitBlocks, dite_eq_left h]
      exact ((continuous_subtype_val.comp (continuous_apply _)).matrix_elem _ _)
    · simp only [joinOrbitBlocks, dite_eq_right h]
      exact continuous_const

end Bost.CrossedProduct

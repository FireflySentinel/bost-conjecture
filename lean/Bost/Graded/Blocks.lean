module

public import Bost.Graded.CrossedProduct
public import Bost.Apply

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator ENNReal unitInterval

namespace Bost.TransferData

open WordKer CrossedProduct

variable {G R : Type} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {L : WordLen G}
  {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε) (D : ClosedGrading G R)

theorem gradedEval_blocks (s : I) (p : Matrix ι ι D.diagonal) (q : Matrix ι' ι' D.diagonal)
    {b : G → ℝ≥0∞} (hb : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hp : ∀ g, ‖D.grouped p g‖ₑ ≤ b g) (hq : ∀ g, ‖D.grouped q g‖ₑ ≤ b g) :
    T.gradedEval D s (Matrix.fromBlocks p 0 0 q) =
      (Matrix.fromBlocks (T.gradedEval D s p) 0 0 (T.gradedEval D s q)).submatrix
        (Equiv.prodSumDistrib T.S ι ι') (Equiv.prodSumDistrib T.S ι ι') := by
  have he : (D.grouped (Matrix.fromBlocks p 0 0 q) : G → Matrix (ι ⊕ ι') (ι ⊕ ι') R) =
      fun g => leftBlock R ι ι' (D.grouped p g) + rightBlock R ι ι' (D.grouped q g) := by
    funext g
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [ClosedGrading.grouped_apply]
  have hEval (i j : T.S) (g : G) :
      (T.κ s).eval (D.grouped (Matrix.fromBlocks p 0 0 q)) i j g =
        Matrix.fromBlocks ((T.κ s).eval (D.grouped p) i j g) 0 0
          ((T.κ s).eval (D.grouped q) i j g) := by
    rw [he, eval_corner (p₁ := D.grouped p) (p₂ := D.grouped q)
      (leftBlock R ι ι') (rightBlock R ι ι')
      (by intros; simp [Matrix.fromBlocks_multiply]) (by intros; simp [Matrix.fromBlocks_multiply])
      (by simp [Matrix.fromBlocks_add]) (leftBlock_bound _ _ _) (rightBlock_bound _ _ _)
      (row_finite (T.finite s hb) hp) (row_finite (T.finite s hb) hq)]
    simp [Matrix.fromBlocks_add]
  ext1 ⟨i, u⟩ ⟨j, v⟩
  apply Subtype.ext
  apply Ell1.ext
  intro g
  rw [gradedEval_apply, hEval]
  rcases u with u | u <;> rcases v with v | v <;> rfl

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (α : IsometricAction ℝ G A)

theorem crossedEval_blocks (s : I) (p : Matrix ι ι (CrossedProduct α))
    (q : Matrix ι' ι' (CrossedProduct α)) {b : G → ℝ≥0∞}
    (hb : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hp : ∀ g, ‖p.map (fun x => x g)‖ₑ ≤ b g) (hq : ∀ g, ‖q.map (fun x => x g)‖ₑ ≤ b g) :
    T.crossedEval α s (Matrix.fromBlocks p 0 0 q) =
      (Matrix.fromBlocks (T.crossedEval α s p) 0 0 (T.crossedEval α s q)).submatrix
        (Equiv.prodSumDistrib T.S ι ι') (Equiv.prodSumDistrib T.S ι ι') := by
  have h (g : G) : ‖(closedGrading α).grouped (p.map (diagonalEquiv α)) g‖ₑ ≤ b g := by
    simpa only [← ofReal_norm, norm_grouped_diagonal] using hp g
  have h' (g : G) : ‖(closedGrading α).grouped (q.map (diagonalEquiv α)) g‖ₑ ≤ b g := by
    simpa only [← ofReal_norm, norm_grouped_diagonal] using hq g
  have hmap : (Matrix.fromBlocks p 0 0 q).map (diagonalEquiv α) =
      Matrix.fromBlocks (p.map (diagonalEquiv α)) 0 0 (q.map (diagonalEquiv α)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  simp only [crossedEval, hmap, T.gradedEval_blocks (closedGrading α) s _ _ hb h h']
  ext1 ⟨i, u⟩ ⟨j, v⟩
  rcases u with u | u <;> rcases v with v | v <;> simp

end Bost.TransferData

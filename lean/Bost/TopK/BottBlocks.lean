import Bost.TopK.Blocks

/-! # The Bott product in other coordinates and on block sums -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
variable {A : Type*} [Ring A]

theorem turn_reindex (e : ι ≃ κ) (x : Matrix κ κ A) :
    turn (x.submatrix e e) = (turn x).submatrix (pair e) (pair e) := by
  have hu : upper (-(x.submatrix e e)) = (upper (-x)).submatrix (pair e) (pair e) := by
    apply Matrix.ext
    rintro (i|i) (k|k) <;> simp [upper,pair,Matrix.one_apply]
  have hl : lower (x.submatrix e e) = (lower x).submatrix (pair e) (pair e) := by
    apply Matrix.ext
    rintro (i|i) (k|k) <;> simp [lower,pair,Matrix.one_apply]
  simp only [turn,hu,hl,submatrix_mul_equiv]

omit [Fintype ι] [Fintype κ] in
theorem one_sub_reindex (e : ι ≃ κ) (q : Matrix κ κ A) :
    1 - q.submatrix e e = (1-q).submatrix e e := by
  rw [show (1 : Matrix ι ι A) = (1 : Matrix κ κ A).submatrix e e from (submatrix_one_equiv e).symm]
  rfl

theorem difference_reindex (e : ι ≃ κ) (p q : Matrix κ κ A) :
    difference (p.submatrix e e) (q.submatrix e e) =
      (difference p q).submatrix (pair e) (pair e) := by
  have hb : fromBlocks (p.submatrix e e) 0 0 ((1-q).submatrix e e) =
      (fromBlocks p 0 0 (1-q)).submatrix (pair e) (pair e) := by
    apply Matrix.ext
    rintro (i|i) (k|k) <;> rfl
  have hn : -((1-q).submatrix e e) = (-(1-q)).submatrix e e := rfl
  simp only [difference,one_sub_reindex,hn,turn_reindex,hb,submatrix_mul_equiv]

omit [Fintype ι] [Fintype κ] in
theorem one_sub_blocks (q : Matrix ι ι A) (q' : Matrix κ κ A) :
    1 - fromBlocks q 0 0 q' = fromBlocks (1-q) 0 0 (1-q') := by
  rw [← fromBlocks_one]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem turn_blocks (x : Matrix ι ι A) (y : Matrix κ κ A) :
    turn (fromBlocks x 0 0 y) =
      (fromBlocks (turn x) 0 0 (turn y)).submatrix (interleave ι κ) (interleave ι κ) := by
  have hu : upper (-(fromBlocks x 0 0 y)) =
      (fromBlocks (upper (-x)) 0 0 (upper (-y))).submatrix (interleave ι κ) (interleave ι κ) := by
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> simp [upper,interleave,Matrix.one_apply]
  have hl : lower (fromBlocks x 0 0 y) =
      (fromBlocks (lower x) 0 0 (lower y)).submatrix (interleave ι κ) (interleave ι κ) := by
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> simp [lower,interleave,Matrix.one_apply]
  simp only [turn,hu,hl,submatrix_mul_equiv,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add]

theorem difference_blocks (p q : Matrix ι ι A) (p' q' : Matrix κ κ A) :
    difference (fromBlocks p 0 0 p') (fromBlocks q 0 0 q') =
      (fromBlocks (difference p q) 0 0 (difference p' q')).submatrix
        (interleave ι κ) (interleave ι κ) := by
  have hb : fromBlocks (fromBlocks p 0 0 p') 0 0 (fromBlocks (1-q) 0 0 (1-q')) =
      (fromBlocks (fromBlocks p 0 0 (1-q)) 0 0 (fromBlocks p' 0 0 (1-q'))).submatrix
        (interleave ι κ) (interleave ι κ) := by
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> rfl
  have hn : -(fromBlocks (1-q) 0 0 (1-q')) = fromBlocks (-(1-q)) 0 0 (-(1-q')) := by
    rw [fromBlocks_neg,neg_zero,neg_zero]
  simp only [difference,one_sub_blocks,hn,turn_blocks,hb,submatrix_mul_equiv,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

end

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Multiplication of an idempotent matrix by the Bott projection, and of its
complement by the constant projection. -/
def productMat (v : Euclid (B 𝕜)) (p : Matrix ι ι A) : Matrix (ι × BI 𝕜) (ι × BI 𝕜) A :=
  skron p (bottE 𝕜 (coord 𝕜 v)) + skron (1-p) (bottE0 𝕜)

theorem product_eq (v : Euclid (B 𝕜)) (p : Proj A ι) : product v p = productMat v p.val := rfl

omit [Fintype ι] [Fintype κ] in
theorem productMat_reindex (e : ι ≃ κ) (v : Euclid (B 𝕜)) (p : Matrix κ κ A) :
    productMat v (p.submatrix e e) =
      (productMat v p).submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
  unfold productMat
  rw [one_sub_reindex]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem productMat_blocks (v : Euclid (B 𝕜)) (p : Matrix ι ι A) (p' : Matrix κ κ A) :
    productMat v (fromBlocks p 0 0 p') =
      (fromBlocks (productMat v p) 0 0 (productMat v p')).submatrix
        (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) := by
  unfold productMat
  rw [one_sub_blocks]
  apply Matrix.ext
  rintro ⟨i|i,b⟩ ⟨k|k,c⟩ <;> simp [skron_apply]

theorem bott_relabel (v : Euclid (B 𝕜)) (e : ι ≃ κ) (p : Proj A ι) :
    bott v (relabel e p) = relabel (nextEquiv 𝕜 e) (bott v p) := by
  apply Subtype.ext
  have hb : base κ A = (base ι A).submatrix (pair e.symm) (pair e.symm) :=
    (congrArg Subtype.val (relabel_ref (A:=A) e)).symm
  change difference (productMat v (p.val.submatrix (pair e.symm) (pair e.symm)))
    (productMat v (base κ A)) =
      (difference (productMat v p.val) (productMat v (base ι A))).submatrix
        (pair (nextEquiv 𝕜 e).symm) (pair (nextEquiv 𝕜 e).symm)
  rw [hb,productMat_reindex,productMat_reindex,difference_reindex]
  rfl

theorem bott_sum (v : Euclid (B 𝕜)) (p : Proj A ι) (q : Proj A κ) :
    bott v (blockSum p q) =
      relabel (distribute 𝕜 ι κ).symm (blockSum (bott v p) (bott v q)) := by
  apply Subtype.ext
  have hb : base (ι ⊕ κ) A =
      (fromBlocks (base ι A) 0 0 (base κ A)).submatrix (interleave ι κ) (interleave ι κ) :=
    (congrArg Subtype.val (blockSum_ref (A:=A) (ι:=ι) (κ:=κ))).symm
  let d := distribute 𝕜 ι κ
  change difference (productMat v ((fromBlocks p.val 0 0 q.val).submatrix
      (interleave ι κ) (interleave ι κ))) (productMat v (base (ι ⊕ κ) A)) =
    ((fromBlocks (difference (productMat v p.val) (productMat v (base ι A))) 0 0
      (difference (productMat v q.val) (productMat v (base κ A)))).submatrix
        (interleave _ _) (interleave _ _)).submatrix (pair d) (pair d)
  rw [hb,productMat_reindex,productMat_reindex,difference_reindex,productMat_blocks,
    productMat_blocks,difference_reindex,difference_blocks]
  apply Matrix.ext
  rintro (i|i) (k|k) <;> rfl

end Bost.TopK

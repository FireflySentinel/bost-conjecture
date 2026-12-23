module

public import Bost.KTheory.StableNull
public import Bost.Analytic.ProjectionDifference

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec GenLoop

namespace Bost.KTheory

variable {A : Type*} [NormedRing A]
    {ι W τ N : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    [Fintype τ] [DecidableEq τ]

private theorem difference_inCoords {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (p q : Matrix X X A) :
    Matrix.reindexRingEquiv A (Equiv.sumCongr e e) (difference p q) =
    difference (Matrix.reindexRingEquiv A e p) (Matrix.reindexRingEquiv A e q) := by
  have hb (a b c d : Matrix X X A) : Matrix.reindexRingEquiv A (Equiv.sumCongr e e)
      (fromBlocks a b c d) = fromBlocks (Matrix.reindexRingEquiv A e a) (Matrix.reindexRingEquiv A e b)
        (Matrix.reindexRingEquiv A e c) (Matrix.reindexRingEquiv A e d) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  simp only [difference,turn,upper,lower,map_mul,hb,map_one,map_zero,map_sub,map_neg]

omit [DecidableEq ι] [DecidableEq τ] in
private theorem reindex_fromBlocks_interleave (a b c d : Matrix (ι⊕ι) (ι⊕ι) A) (e f g h : Matrix τ τ A) :
    Matrix.reindexRingEquiv A (interleave (ι⊕ι) τ).symm
      (fromBlocks (fromBlocks a b c d) 0 0 (fromBlocks e f g h)) =
      fromBlocks (fromBlocks a 0 0 e) (fromBlocks b 0 0 f)
        (fromBlocks c 0 0 g) (fromBlocks d 0 0 h) := by
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

private theorem difference_block (p q : Matrix (ι⊕ι) (ι⊕ι) A) (r s : Matrix τ τ A) :
    Matrix.reindexRingEquiv A (interleave (ι⊕ι) τ).symm
      (fromBlocks (difference p q) 0 0 (difference r s)) =
      difference (fromBlocks p 0 0 r) (fromBlocks q 0 0 s) := by
  let ψ := Matrix.reindexRingEquiv A (interleave (ι⊕ι) τ).symm
  have hb (a b c d : Matrix (ι⊕ι) (ι⊕ι) A) (e f g h : Matrix τ τ A) :
      ψ (fromBlocks (fromBlocks a b c d) 0 0 (fromBlocks e f g h)) =
        fromBlocks (fromBlocks a 0 0 e) (fromBlocks b 0 0 f)
          (fromBlocks c 0 0 g) (fromBlocks d 0 0 h) :=
    reindex_fromBlocks_interleave a b c d e f g h
  have hm (a b : Matrix ((ι⊕ι)⊕(ι⊕ι)) ((ι⊕ι)⊕(ι⊕ι)) A)
      (c d : Matrix (τ⊕τ) (τ⊕τ) A) : fromBlocks (a*b) 0 0 (c*d) =
        fromBlocks a 0 0 c * fromBlocks b 0 0 d := by simp [fromBlocks_multiply]
  have hc : (1 : Matrix ((ι⊕ι)⊕τ) ((ι⊕ι)⊕τ) A)-fromBlocks q 0 0 s =
      fromBlocks (1-q) 0 0 (1-s) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [Matrix.one_apply]
  have hturn (x : Matrix (ι⊕ι) (ι⊕ι) A) (y : Matrix τ τ A) :
      ψ (fromBlocks (turn x) 0 0 (turn y)) = turn (fromBlocks x 0 0 y) := by
    simp only [turn,upper,lower,hm,map_mul,hb,fromBlocks_one,fromBlocks_zero,
      Matrix.fromBlocks_neg,neg_zero]
  rw [difference,difference,difference,hm,hm,map_mul,map_mul,hturn,hb,hturn,hc]
  simp [Matrix.fromBlocks_neg]

open Bost.Analytic

private def orderedBlockCoords (ι τ : Type) :
    (((ι ⊕ ι) ⊕ τ) ⊕ ((ι ⊕ ι) ⊕ τ)) ≃ (((ι ⊕ ι) ⊕ τ) ⊕ ((ι ⊕ ι) ⊕ τ)) :=
  (interleave (ι⊕ι) τ).trans ((Equiv.sumCongr (differenceCoords ι) (Equiv.refl (τ⊕τ))).trans
    (interleave (ι⊕ι) τ).symm)

private theorem orderedBlockCoords_base :
    Matrix.reindexRingEquiv A (orderedBlockCoords ι τ) (base ((ι⊕ι)⊕τ) A) = base ((ι⊕ι)⊕τ) A := by
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [orderedBlockCoords, differenceCoords, interleave, base, Matrix.one_apply]

private theorem orderedBlock_difference (p : Proj A ι) (C : Matrix τ τ A) (hC : C*C=C) :
    Matrix.reindexRingEquiv A (orderedBlockCoords ι τ)
      (difference (fromBlocks p.val 0 0 C) (fromBlocks (base ι A) 0 0 C)) =
      (blockSum (blockSum p (reference A ι)) (reference A τ)).val := by
  rw [← difference_block, difference_self hC]
  have he := congrArg Subtype.val (orderedDifference_ref p)
  change (difference p.val (base ι A)).submatrix (differenceCoords ι) (differenceCoords ι) = _ at he
  rw [blockSum]
  apply Matrix.ext
  intro i j
  have hm (x : (((ι⊕ι)⊕τ)⊕((ι⊕ι)⊕τ))) :
      interleave (ι⊕ι) τ ((orderedBlockCoords ι τ).symm x) =
      (Equiv.sumCongr (differenceCoords ι) (Equiv.refl (τ⊕τ))) (interleave (ι⊕ι) τ x) := by
    rcases x with ((x|x)|(x|x)) <;> rfl
  change (fromBlocks (difference p.val (base ι A)) 0 0 (base τ A))
    (interleave (ι⊕ι) τ ((orderedBlockCoords ι τ).symm i))
    (interleave (ι⊕ι) τ ((orderedBlockCoords ι τ).symm j)) = _
  rw [hm,hm]
  rcases i with ((i|i)|(i|i)) <;> rcases j with ((j|j)|(j|j)) <;>
    first | exact congrFun (congrFun he _ ) _ | rfl

theorem stablyNull_of_block_index (p : Cubes A ι N)
    (Q R : C(I × (N→I), Matrix W W A)) (hQ : ∀ z,Q z*Q z=Q z)
    (hR : ∀ z,R z*R z=R z)
    (e : W ≃ (ι⊕ι)⊕τ) (C : Matrix τ τ A) (hC : C*C=C)
    (hQ0 : ∀ x, Matrix.reindexRingEquiv A e (Q (0,x)) = fromBlocks (p x).val 0 0 C)
    (hR0 : ∀ x, Matrix.reindexRingEquiv A e (R (0,x)) = fromBlocks (base ι A) 0 0 C)
    (h1 : ∀ x,Q (1,x)=R (1,x)) (hrel : ∀ x∈Cube.boundary N,∀ s,Q (s,x)=R (s,x)) :
    StablyNull p := by
  let φ := Matrix.reindexRingEquiv A (Equiv.sumCongr e e)
  let ψ := Matrix.reindexRingEquiv A (orderedBlockCoords ι τ)
  let H (z : I × (N→I)) : Proj A ((ι⊕ι)⊕τ) :=
    ⟨ψ (φ (difference (Q z) (R z))),by rw [← map_mul,← map_mul,difference_idem (hQ z) (hR z)]⟩
  have hH : Continuous H := ((continuous_difference Q.continuous R.continuous).matrix_submatrix
    (Equiv.sumCongr e e).symm (Equiv.sumCongr e e).symm |>.matrix_submatrix
      (orderedBlockCoords ι τ).symm (orderedBlockCoords ι τ).symm).subtype_mk _
  have hbase (q : Matrix W W A) (hq : q*q=q) : ψ (φ (difference q q)) = base ((ι⊕ι)⊕τ) A := by
    rw [difference_self hq]
    have hb : φ (base W A) = base ((ι⊕ι)⊕τ) A := by
      apply Matrix.ext
      rintro (i|i) (j|j) <;> simp [φ, Matrix.reindexRingEquiv, base, Matrix.one_apply]
    rw [hb]
    exact orderedBlockCoords_base
  have h0 (x : N→I) : H (0,x) = (Cubes.right τ (Cubes.right ι p)) x := by
    apply Subtype.ext
    change ψ (φ (difference (Q (0,x)) (R (0,x)))) = _
    rw [difference_inCoords, hQ0, hR0]
    exact orderedBlock_difference (p x) C hC
  have h1' (x : N→I) : H (1,x)=reference A ((ι⊕ι)⊕τ) := by
    apply Subtype.ext
    change ψ (φ (difference (Q (1,x)) (R (1,x)))) = _
    rw [h1]
    exact hbase _ (hR _)
  have hrel' (s : I) (x : N→I) (hx : x∈Cube.boundary N) : H (s,x)=reference A ((ι⊕ι)⊕τ) := by
    apply Subtype.ext
    change ψ (φ (difference (Q (s,x)) (R (s,x)))) = _
    rw [hrel x hx s]
    exact hbase _ (hR _)
  have hh : GenLoop.Homotopic (Cubes.right τ (Cubes.right ι p)) GenLoop.const :=
    ⟨⟨⟨H,hH⟩,h0,h1'⟩,fun s x hx => (hrel' s x hx).trans ((Cubes.right τ (Cubes.right ι p)).property x hx).symm⟩
  exact stablyNull_of_expands ((Cubes.Expands.right_block (κ:=ι) p).trans
    (Cubes.Expands.right_block (κ:=τ) (Cubes.right ι p))) hh

end Bost.KTheory

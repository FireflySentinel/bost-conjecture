module

public import Bost.TopK.SizedMap

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy unitInterval
open Matrix Bost.TopK Bost.Spec

namespace Bost.Analytic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedRing E]

def differenceCoords (ι : Type) : ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ≃ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm ι ι)

def orderedDifference (p r : Proj E ι) : Proj E (ι ⊕ ι) :=
  ⟨(difference p.val r.val).submatrix (differenceCoords ι) (differenceCoords ι), by
    rw [submatrix_mul_equiv, difference_idem p.property r.property]⟩

@[simp] theorem orderedDifference_self (p : Proj E ι) :
    orderedDifference p p = reference E (ι ⊕ ι) := by
  apply Subtype.ext
  change (difference p.val p.val).submatrix _ _ = _
  rw [difference_self p.property]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [differenceCoords, reference, base]

theorem difference_reference_blocks (P : Matrix (ι ⊕ ι) (ι ⊕ ι) E) :
    difference P (base ι E) = fromBlocks
      (fromBlocks P.toBlocks₁₁ (0 : Matrix ι ι E) 0 1)
      (fromBlocks (0 : Matrix ι ι E) P.toBlocks₁₂ 0 0)
      (fromBlocks (0 : Matrix ι ι E) 0 P.toBlocks₂₁ 0)
      (fromBlocks (0 : Matrix ι ι E) 0 0 P.toBlocks₂₂) := by
  let R := base ι E
  let C : Matrix (ι ⊕ ι) (ι ⊕ ι) E := 1 - R
  have hR : R * R = R := (reference E ι).property
  have hC : C * C = C := comp_idem hR
  have hRC : R * C = 0 := by
    change R * (1 - R) = 0
    rw [mul_sub, mul_one, hR, sub_self]
  have hCR : C * R = 0 := by
    change (1 - R) * R = 0
    rw [sub_mul, one_mul, hR, sub_self]
  have hc : C = fromBlocks (0 : Matrix ι ι E) 0 0 1 := by
    change 1 - fromBlocks (1 : Matrix ι ι E) 0 0 0 = _
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [Matrix.one_apply]
  have ht : turn C = fromBlocks R (-C) C R := by
    rw [turn_idem hC, show 1 - C = R from sub_sub_cancel _ _]
  have ht' : turn (-C) = fromBlocks R C (-C) R := by
    have hprod : turn C * fromBlocks R C (-C) R = 1 := by
      rw [ht, fromBlocks_multiply]
      simp only [hR, hC, hRC, hCR, neg_mul, mul_neg, neg_neg, neg_zero, add_zero]
      have hr : R + C = 1 := show R + (1 - R) = 1 by abel
      rw [hr, add_comm C R, hr, fromBlocks_one]
    calc
      turn (-C) = turn (-C) * (turn C * fromBlocks R C (-C) R) := by rw [hprod, mul_one]
      _ = _ := by simp only [← mul_assoc, show turn (-C) * turn C = 1 from by
        simpa only [neg_neg] using turn_cancel (-C), one_mul]
  change turn C * fromBlocks P 0 0 C * turn (-C) = _
  rw [ht, ht', fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, hC, hRC, hCR]
  rw [← Matrix.fromBlocks_toBlocks P]
  simp [R, base, hc, fromBlocks_multiply]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp

@[simp] theorem orderedDifference_ref (p : Proj E ι) :
    orderedDifference p (reference E ι) = blockSum p (reference E ι) := by
  apply Subtype.ext
  change (difference p.val (base ι E)).submatrix _ _ = _
  rw [difference_reference_blocks]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [differenceCoords, blockSum, interleave, reference, base] <;> rfl

variable {𝕜 : Type} [RCLike 𝕜] {Q : Type*} [NormedRing Q]
    [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]

@[simp] theorem onProj_orderedDifference (f : E →A[𝕜] Q) (p r : Proj E ι) :
    onProj f (orderedDifference p r) = orderedDifference (onProj f p) (onProj f r) := by
  apply Subtype.ext
  change (onMatrix f (difference p.val r.val)).submatrix _ _ = _
  rw [onDifference]
  rfl

theorem continuous_orderedDifference {Z : Type*} [TopologicalSpace Z] {p r : Z → Proj E ι}
    (hp : Continuous p) (hr : Continuous r) :
    Continuous fun z => orderedDifference (p z) (r z) :=
  ((continuous_difference hp.subtype_val hr.subtype_val).matrix_submatrix
    (differenceCoords ι) (differenceCoords ι)).subtype_mk _

end Bost.Analytic

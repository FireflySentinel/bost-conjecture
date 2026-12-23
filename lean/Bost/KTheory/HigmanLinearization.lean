module

public import Bost.KTheory.ComplexClutchExponential
public import Bost.KTheory.LaurentAffineHomotopy

@[expose] public noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval
open Matrix Bost.Spec

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]


def polynomialEval {d : ℕ} (a : Fin (d+1) → A) (z : ℂ) : A :=
  ∑ i : Fin (d+1), z^i.val • a i

omit [CompleteSpace A] in
theorem polynomialEval_split {d : ℕ} (a : Fin (d+2) → A) (z : ℂ) :
    polynomialEval a z = polynomialEval (fun i : Fin (d+1) => a i.castSucc) z +
      z^(d+1) • a (Fin.last (d+1)) := by
  unfold polynomialEval
  rw [Fin.sum_univ_castSucc]
  rfl

omit [CompleteSpace A] in
theorem continuous_polynomialEval {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a : Fin (d+1) → X → A} (ha : ∀ i, Continuous (a i)) {z : X → ℂ} (hz : Continuous z) :
    Continuous fun x => polynomialEval (fun i => a i x) (z x) :=
  continuous_finsetSum _ fun i _ => (hz.pow i.val).smul (ha i)

def higmanCoeff {d : ℕ} (a : Fin (d+3) → Matrix ι ι A) (i : Fin (d+2)) :
    Matrix (ι⊕ι) (ι⊕ι) A :=
  fromBlocks (a i.castSucc) (if i=1 then -1 else 0)
    (if i=Fin.last (d+1) then a (Fin.last (d+2)) else 0) (if i=0 then 1 else 0)

omit [NormedAlgebra ℂ A] [CompleteSpace A] [Fintype ι] in
theorem continuous_higmanCoeff {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a : Fin (d+3) → X → Matrix ι ι A} (ha : ∀ i, Continuous (a i)) (i : Fin (d+2)) :
    Continuous fun x => higmanCoeff (fun j => a j x) i := by
  unfold higmanCoeff
  exact (ha i.castSucc).matrix_fromBlocks continuous_const
    (by split_ifs; exacts [ha _,continuous_const]) continuous_const

omit [CompleteSpace A] in
theorem polynomialEval_higman_block {d : ℕ} (a : Fin (d+3) → Matrix ι ι A) (z : ℂ) :
    polynomialEval (higmanCoeff a) z = fromBlocks
      (polynomialEval (fun i : Fin (d+2) => a i.castSucc) z)
      (-(z • (1 : Matrix ι ι A))) (z^(d+1) • a (Fin.last (d+2))) 1 := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simp [polynomialEval,higmanCoeff,Matrix.sum_apply]
  · simp only [polynomialEval,Matrix.sum_apply,Matrix.smul_apply,higmanCoeff,fromBlocks_apply₁₂,Matrix.neg_apply]
    rw [Finset.sum_eq_single (1 : Fin (d+2))]
    · simp
    · intro k _ hk
      rw [ite_eq_right hk,Matrix.zero_apply,smul_zero]
    · simp
  · simp only [polynomialEval,Matrix.sum_apply,Matrix.smul_apply,higmanCoeff,fromBlocks_apply₂₁]
    rw [Finset.sum_eq_single (Fin.last (d+1))]
    · simp
    · intro k _ hk
      rw [ite_eq_right hk,Matrix.zero_apply,smul_zero]
    · simp
  · simp only [polynomialEval,Matrix.sum_apply,Matrix.smul_apply,higmanCoeff,fromBlocks_apply₂₂]
    rw [Finset.sum_eq_single (0 : Fin (d+2))]
    · simp
    · intro k _ hk
      rw [ite_eq_right hk,Matrix.zero_apply,smul_zero]
    · simp

omit [CompleteSpace A] in
theorem higman_factor {d : ℕ} (a : Fin (d+3) → Matrix ι ι A) (z : ℂ) :
    polynomialEval (higmanCoeff a) z =
      upper (-(z • (1 : Matrix ι ι A))) * fromBlocks (polynomialEval a z) 0 0 1 *
        lower (z^(d+1) • a (Fin.last (d+2))) := by
  rw [polynomialEval_higman_block,upper,lower,fromBlocks_multiply,fromBlocks_multiply]
  simp only [mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add]
  have h : (-(z • (1 : Matrix ι ι A)))*(z^(d+1) • a (Fin.last (d+2))) =
      -(z^(d+2) • a (Fin.last (d+2))) := by
    rw [neg_mul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,← pow_succ']
  rw [h,polynomialEval_split a]
  congr 1
  abel

def upperShearUnit (x : Matrix ι ι A) : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ where
  val := upper x
  inv := upper (-x)
  val_inv := upper_cancel x
  inv_val := by simpa using upper_cancel (-x)

def lowerShearUnit (x : Matrix ι ι A) : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ where
  val := lower x
  inv := lower (-x)
  val_inv := lower_cancel x
  inv_val := by simpa using lower_cancel (-x)

omit [NormedAlgebra ℂ A] in
theorem continuous_upperShearUnit : Continuous (upperShearUnit (A:=A) (ι:=ι)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const

omit [NormedAlgebra ℂ A] in
theorem continuous_lowerShearUnit : Continuous (lowerShearUnit (A:=A) (ι:=ι)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_const.matrix_fromBlocks continuous_const continuous_id continuous_const

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem upperShearUnit_zero : upperShearUnit (0 : Matrix ι ι A)=1 := by
  apply Units.ext
  simp [upperShearUnit,upper,fromBlocks_one]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem lowerShearUnit_zero : lowerShearUnit (0 : Matrix ι ι A)=1 := by
  apply Units.ext
  simp [lowerShearUnit,lower,fromBlocks_one]

end Bost.KTheory.Toeplitz

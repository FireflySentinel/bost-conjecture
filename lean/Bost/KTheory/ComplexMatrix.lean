module

public import Bost.KTheory.LaurentApproximation
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open Matrix Bost.KTheory.Toeplitz

namespace Bost.KTheory

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {ι : Type}
  [Fintype ι] [DecidableEq ι]

def matrixComplexCoordinates (p : Matrix ι ι (Cplx A)) : Cplx (Matrix ι ι A) :=
  ⟨p.map Cplx.re,p.map Cplx.im⟩

omit [NormedAlgebra ℝ A] in
private theorem matrixComplexCoordinates_one :
    matrixComplexCoordinates (1 : Matrix ι ι (Cplx A)) = 1 := by
  apply Cplx.ext <;> apply Matrix.ext <;> intro i j <;> by_cases h : i=j <;>
    simp [matrixComplexCoordinates,h]

omit [Fintype ι] [DecidableEq ι] in
private theorem matrixComplexCoordinates_smul (r : ℂ) (p : Matrix ι ι (Cplx A)) :
    matrixComplexCoordinates (r • p) = r • matrixComplexCoordinates p := by
  apply Cplx.ext <;> apply Matrix.ext <;> intro i j <;> rfl

def matrixComplexEquiv : Matrix ι ι (Cplx A) ≃ₐ[ℂ] Cplx (Matrix ι ι A) where
  toFun := matrixComplexCoordinates
  invFun p := Matrix.of fun i j => ⟨p.re i j,p.im i j⟩
  left_inv p := by ext i j <;> rfl
  right_inv p := by apply Cplx.ext <;> rfl
  map_mul' p q := by
    apply Cplx.ext
    · apply Matrix.ext
      intro i j
      change (∑ k,p i k*q k j).re = _
      rw [show (∑ k,p i k*q k j).re = ∑ k,(p i k*q k j).re from map_sum Cplx.reL _ _]
      simp [matrixComplexCoordinates,Matrix.mul_apply,Finset.sum_sub_distrib]
    · apply Matrix.ext
      intro i j
      change (∑ k,p i k*q k j).im = _
      rw [show (∑ k,p i k*q k j).im = ∑ k,(p i k*q k j).im from map_sum Cplx.imL _ _]
      simp [matrixComplexCoordinates,Matrix.mul_apply,Finset.sum_add_distrib]
  map_add' p q := by apply Cplx.ext <;> rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      matrixComplexCoordinates_smul,matrixComplexCoordinates_one]

@[simp] theorem matrixComplexEquiv_re (p : Matrix ι ι (Cplx A)) (i j : ι) :
    (matrixComplexEquiv p).re i j = (p i j).re := rfl
@[simp] theorem matrixComplexEquiv_im (p : Matrix ι ι (Cplx A)) (i j : ι) :
    (matrixComplexEquiv p).im i j = (p i j).im := rfl

theorem matrixComplexEquiv_continuous : Continuous (matrixComplexEquiv (A:=A) (ι:=ι)) := by
  apply Cplx.continuous_mk
  · apply continuous_matrix
    intro i j
    exact Cplx.continuous_re.comp (continuous_id.matrix_elem i j)
  · apply continuous_matrix
    intro i j
    exact Cplx.continuous_im.comp (continuous_id.matrix_elem i j)

theorem matrixComplexEquiv_symm_continuous : Continuous (matrixComplexEquiv (A:=A) (ι:=ι)).symm := by
  apply continuous_matrix
  intro i j
  exact Cplx.continuous_mk (Cplx.continuous_re.matrix_elem i j) (Cplx.continuous_im.matrix_elem i j)

theorem matrixComplexEquiv_conj (p : Matrix ι ι (Cplx A)) :
    matrixComplexEquiv (p.map cplxConjugation) = cplxConjugation (matrixComplexEquiv p) := by
  apply Cplx.ext <;> apply Matrix.ext <;> intro i j <;> rfl

theorem matrixComplexEquiv_symm_conj (p : Cplx (Matrix ι ι A)) :
    matrixComplexEquiv.symm (cplxConjugation p) = (matrixComplexEquiv.symm p).map cplxConjugation := by
  apply (matrixComplexEquiv (ι:=ι) (A:=A)).injective
  rw [AlgEquiv.apply_symm_apply,matrixComplexEquiv_conj,AlgEquiv.apply_symm_apply]

end Bost.KTheory

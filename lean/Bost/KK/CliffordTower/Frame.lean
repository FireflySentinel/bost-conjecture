module

public import Bost.KK.CliffordTower.Cycle

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace
  Kronecker

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal
  Suspension

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

section Frames

variable {κ κ₂ : Type} [Fintype κ] [DecidableEq κ] [Fintype κ₂] [DecidableEq κ₂] {n : ℕ}
  (F : Frame κ n) (F₂ : Frame κ₂ 1)

def Frame.product : Frame (κ × κ₂) (n + 1) where
  grading := F.grading ⊗ₖ F₂.grading
  gen := Fin.snoc (fun i => F.gen i ⊗ₖ 1) (F.grading ⊗ₖ F₂.gen 0)
  star_grading := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, F.star_grading,
      F₂.star_grading]
  grading_square := by
    rw [← Matrix.mul_kronecker_mul, F.grading_square, F₂.grading_square, Matrix.one_kronecker_one]
  star_gen i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, F.star_grading,
        F₂.star_gen]
    | cast i =>
      rw [Fin.snoc_castSucc, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, F.star_gen, star_one]
  anti_grading i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, F₂.anti_grading]
      ext a b
      simp [Matrix.kroneckerMap_apply]
    | cast i =>
      rw [Fin.snoc_castSucc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        F.anti_grading, Matrix.mul_one, Matrix.one_mul]
      ext a b
      simp [Matrix.kroneckerMap_apply]
  anti i j := by
    have hg : F₂.gen 0 * F₂.gen 0 = 1 := by
      have h := F₂.anti 0 0
      rw [ite_eq_left rfl, ← two_mul, ← one_add_one_eq_two] at h
      have h' : (2 : ℝ) • (F₂.gen 0 * F₂.gen 0) = (2 : ℝ) • (1 : Matrix κ₂ κ₂ ℝ) := by
        rw [two_smul, two_smul, ← h, add_mul, one_mul]
      exact smul_right_injective _ (two_ne_zero' ℝ) h'
    have htwo : (1 : Matrix κ κ ℝ) ⊗ₖ (1 : Matrix κ₂ κ₂ ℝ) + 1 ⊗ₖ 1 = 2 := by
      rw [Matrix.one_kronecker_one, one_add_one_eq_two]
    have hmix (i : Fin n) : (F.gen i ⊗ₖ (1 : Matrix κ₂ κ₂ ℝ)) * (F.grading ⊗ₖ F₂.gen 0) +
        (F.grading ⊗ₖ F₂.gen 0) * (F.gen i ⊗ₖ 1) = 0 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, F.anti_grading, Matrix.one_mul,
        Matrix.mul_one]
      ext a b
      simp [Matrix.kroneckerMap_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [ite_eq_left rfl, Fin.snoc_last, ← Matrix.mul_kronecker_mul, F.grading_square, hg]
        exact htwo
      | cast j =>
        rw [ite_eq_right (Fin.castSucc_lt_last j).ne', Fin.snoc_last, Fin.snoc_castSucc, add_comm]
        exact hmix j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [ite_eq_right (Fin.castSucc_lt_last i).ne, Fin.snoc_last, Fin.snoc_castSucc]
        exact hmix i
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.add_kronecker, F.anti]
        simp only [Fin.castSucc_inj]
        split
        · rw [← one_add_one_eq_two, Matrix.add_kronecker, htwo]
        · exact Matrix.zero_kronecker _

def cross (w : Coord κ) (w₂ : Coord κ₂) : Coord (κ × κ₂) :=
  WithLp.toLp 2 fun p => w p.1 * w₂ p.2

omit [Fintype κ] [DecidableEq κ] [Fintype κ₂] [DecidableEq κ₂] in
theorem cross_apply (w : Coord κ) (w₂ : Coord κ₂) (p : κ × κ₂) :
    cross w w₂ p = w p.1 * w₂ p.2 := rfl

omit [DecidableEq κ] [DecidableEq κ₂] in
theorem inner_cross (w w' : Coord κ) (w₂ w₂' : Coord κ₂) :
    ⟪cross w w₂, cross w' w₂'⟫_ℝ = ⟪w, w'⟫_ℝ * ⟪w₂, w₂'⟫_ℝ := by
  simp only [PiLp.inner_apply, cross_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrixOp_cross (A : Matrix κ κ ℝ) (B : Matrix κ₂ κ₂ ℝ) (w : Coord κ) (w₂ : Coord κ₂) :
    matrixOp (κ × κ₂) (A ⊗ₖ B) (cross w w₂) = cross (matrixOp κ A w) (matrixOp κ₂ B w₂) := by
  ext p
  change ∑ q : κ × κ₂, (A p.1 q.1 * B p.2 q.2) * (w q.1 * w₂ q.2) =
    (∑ i, A p.1 i * w i) * ∑ j, B p.2 j * w₂ j
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_single (w : Coord κ) : ∑ i, w i • EuclideanSpace.single i (1 : ℝ) = w := by
  simpa using (EuclideanSpace.basisFun κ ℝ).sum_repr w

theorem sum_cross (w : Coord κ) (w₂ : Coord κ₂) :
    ∑ p : κ × κ₂, (w p.1 * w₂ p.2) • EuclideanSpace.single p (1 : ℝ) = cross w w₂ :=
  sum_single (cross w w₂)

omit [Fintype κ] [Fintype κ₂] in
theorem cross_single (i : κ) (j : κ₂) :
    cross (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      EuclideanSpace.single (i, j) (1 : ℝ) := by
  ext p
  simp only [cross_apply, PiLp.single_apply, Prod.ext_iff]
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = j <;> simp [h₁, h₂]

end Frames


end Bost.KK.CliffordTower

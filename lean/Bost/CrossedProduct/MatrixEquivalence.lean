module

public import Bost.CrossedProduct.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (α : IsometricAction 𝕜 G A)

def matrixAction (ι : Type) [Fintype ι] [DecidableEq ι] : IsometricAction 𝕜 G (Matrix ι ι A) where
  toMonoidHom := {
    toFun g := (α g).mapMatrix
    map_one' := RingEquiv.ext fun _ => Matrix.ext fun _ _ => α.one_apply _
    map_mul' g h := RingEquiv.ext fun _ => Matrix.ext fun _ _ => α.mul_apply g h _ }
  norm_toMonoidHom g a := by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    congr 1
    apply congrArg (Finset.univ.sup)
    funext i
    apply Finset.sum_congr rfl
    intro j _
    exact Subtype.ext (α.norm_apply g (a i j))
  smul_toMonoidHom g c a := Matrix.ext fun i j => α.map_smul g c (a i j)

omit [CompleteSpace A] in
@[simp] theorem matrixAction_apply (g : G) (a : Matrix ι ι A) (i j : ι) :
    matrixAction α ι g a i j = α g (a i j) := rfl

def matrixEntries (a : CrossedProduct (matrixAction α ι)) : Matrix ι ι (CrossedProduct α) :=
  fun i j => CrossedProduct.mk (fun g => a g i j)
    (a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => Ell1.matrix_norm_entry_le (a g) i j)

omit [CompleteSpace A] in
@[simp] theorem matrixEntries_apply (a : CrossedProduct (matrixAction α ι)) (i j : ι) (g : G) :
    matrixEntries α a i j g = a g i j := rfl

def matrixCoefficients (a : Matrix ι ι (CrossedProduct α)) : CrossedProduct (matrixAction α ι) :=
  CrossedProduct.mk (fun g i j => a i j g) (by
    have h : Summable fun g => ∑ i, ∑ j, ‖a i j g‖ :=
      summable_sum fun i _ => summable_sum fun j _ => (a i j).summable_norm
    exact h.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => Ell1.matrix_norm_le_sum (fun i j => a i j g))

omit [CompleteSpace A] in
@[simp] theorem matrixCoefficients_apply (a : Matrix ι ι (CrossedProduct α)) (g : G) (i j : ι) :
    matrixCoefficients α a g i j = a i j g := rfl

private def matrixEntryLinear (i j : ι) : Matrix ι ι A →L[𝕜] A :=
  LinearMap.mkContinuous {
    toFun a := a i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } 1 (fun a => by
      change ‖a i j‖ ≤ 1 * ‖a‖
      simpa only [one_mul] using Ell1.matrix_norm_entry_le a i j)

theorem matrixEntries_mul (a b : CrossedProduct (matrixAction α ι)) :
    matrixEntries α (a * b) = matrixEntries α a * matrixEntries α b := by
  apply Matrix.ext
  intro i j
  apply CrossedProduct.ext
  intro k
  have he := (summable_mul_conv a b k).map_tsum (matrixEntryLinear (𝕜 := 𝕜) (A := A) i j)
    (matrixEntryLinear (𝕜 := 𝕜) (A := A) i j).continuous
  change (∑' g, a g * matrixAction α ι g (b (g⁻¹ * k))) i j =
    ∑' g, (a g * matrixAction α ι g (b (g⁻¹ * k))) i j at he
  have hsum := map_sum (eval (α := α) k) (fun v => matrixEntries α a i v * matrixEntries α b v j) Finset.univ
  simp only [eval_apply] at hsum
  rw [matrixEntries_apply, mul_apply, Matrix.mul_apply, hsum]
  refine he.trans ?_
  simp only [Matrix.mul_apply, matrixAction_apply, mul_apply, matrixEntries_apply]
  exact Summable.tsum_finsetSum (fun v _ => summable_mul_conv (matrixEntries α a i v) (matrixEntries α b v j) k)

def matrixCrossedRingEquiv : CrossedProduct (matrixAction α ι) ≃+* Matrix ι ι (CrossedProduct α) where
  toFun := matrixEntries α
  invFun := matrixCoefficients α
  left_inv _ := CrossedProduct.ext fun _ => Matrix.ext fun _ _ => rfl
  right_inv _ := Matrix.ext fun _ _ => CrossedProduct.ext fun _ => rfl
  map_add' _ _ := Matrix.ext fun _ _ => CrossedProduct.ext fun _ => rfl
  map_mul' := matrixEntries_mul α

def matrixCrossedProductEquiv : CrossedProduct (matrixAction α ι) ≃ₐ[𝕜] Matrix ι ι (CrossedProduct α) where
  __ := matrixCrossedRingEquiv α
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change c • (matrixCrossedRingEquiv α) 1 = c • 1
    rw [map_one]

theorem continuous_matrixEntries : Continuous (matrixEntries α (ι := ι)) := by
  have he (i j : ι) (a : CrossedProduct (matrixAction α ι)) : ‖matrixEntries α a i j‖ ≤ ‖a‖ := by
    rw [norm_eq_tsum, norm_eq_tsum]
    exact (matrixEntries α a i j).summable_norm.tsum_le_tsum
      (fun g => Ell1.matrix_norm_entry_le (a g) i j) a.summable_norm
  apply continuous_matrix
  intro i j
  exact (LinearMap.mkContinuous {
    toFun := fun a => matrixEntries α a i j
    map_add' := fun _ _ => CrossedProduct.ext fun _ => rfl
    map_smul' := fun _ _ => CrossedProduct.ext fun _ => rfl } 1
      (fun a => by
        change ‖matrixEntries α a i j‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using he i j a) :
    CrossedProduct (matrixAction α ι) →L[𝕜] CrossedProduct α).continuous

theorem norm_matrixCoefficients_le (a : Matrix ι ι (CrossedProduct α)) :
    ‖matrixCoefficients α a‖ ≤ Fintype.card ι * ‖a‖ := by
  have hS (i : ι) : Summable fun g => ∑ j, ‖a i j g‖ :=
    summable_sum fun j _ => (a i j).summable_norm
  rw [norm_eq_tsum]
  calc
    _ ≤ ∑' g, ∑ i, ∑ j, ‖a i j g‖ := (matrixCoefficients α a).summable_norm.tsum_le_tsum
      (fun g => Ell1.matrix_norm_le_sum (fun i j => a i j g)) (summable_sum fun i _ => hS i)
    _ = ∑ i, ∑ j, ‖a i j‖ := by
      rw [Summable.tsum_finsetSum fun i _ => hS i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Summable.tsum_finsetSum fun j _ => (a i j).summable_norm]
      exact Finset.sum_congr rfl fun j _ => (norm_eq_tsum _).symm
    _ ≤ ∑ _i : ι, ‖a‖ := Finset.sum_le_sum fun i _ => Ell1.matrix_row_sum_le a i
    _ = Fintype.card ι * ‖a‖ := by simp

theorem continuous_matrixCoefficients : Continuous (matrixCoefficients α (ι := ι)) :=
  AddMonoidHomClass.continuous_of_bound (matrixCrossedRingEquiv (ι := ι) α).symm _ (norm_matrixCoefficients_le α)

def matrixCrossedProductHomeomorph : CrossedProduct (matrixAction α ι) ≃ₜ Matrix ι ι (CrossedProduct α) where
  toEquiv := (matrixCrossedRingEquiv α).toEquiv
  continuous_toFun := continuous_matrixEntries α
  continuous_invFun := continuous_matrixCoefficients α

end Bost.CrossedProduct

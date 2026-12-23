module

public import Bost.KK.Bott11.Plane.Entries

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

attribute [local irreducible] coord qCoord reflect

def lowerUnit : Matrix Spin Spin 𝕜 := !![0, 0; 1, 0]

def upperUnit : Matrix Spin Spin 𝕜 := !![0, 1; 0, 0]

def parityUnit : Matrix Spin Spin 𝕜 := !![1, 0; 0, -1]

def F : SOp 𝕜 := tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜) +
  tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜)

def gamma : SOp 𝕜 := tensorMat 𝕜 (parityUnit 𝕜) 1

def reflection : SOp 𝕜 := tensorMat 𝕜 1 (reflect 𝕜)

theorem tensorMat_star (A : Matrix Spin Spin 𝕜) (T : Op 𝕜) :
    star (tensorMat 𝕜 A T) = tensorMat 𝕜 (star A) (star T) := by
  rw [tensorMat, opMatrix_star, tensorMat]
  congr 1
  funext i j
  simp [Matrix.star_apply, star_smul]

theorem tensorMat_zero_left (T : Op 𝕜) : tensorMat 𝕜 0 T = 0 := by
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_apply]

theorem tensorMat_neg_left (A : Matrix Spin Spin 𝕜) (T : Op 𝕜) :
    tensorMat 𝕜 (-A) T = -tensorMat 𝕜 A T := by
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_apply, neg_smul, Finset.sum_neg_distrib]

theorem tensorMat_add_left (A B : Matrix Spin Spin 𝕜) (T : Op 𝕜) :
    tensorMat 𝕜 (A + B) T = tensorMat 𝕜 A T + tensorMat 𝕜 B T := by
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_apply, add_smul, Finset.sum_add_distrib]

theorem tensorMat_sub_right (A : Matrix Spin Spin 𝕜) (T S : Op 𝕜) :
    tensorMat 𝕜 A (T - S) = tensorMat 𝕜 A T - tensorMat 𝕜 A S := by
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_apply, smul_sub, Finset.sum_sub_distrib]

theorem tensorMat_one_one : tensorMat 𝕜 1 1 = 1 := by
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_one_apply]

theorem star_lowerUnit : star (lowerUnit 𝕜) = upperUnit 𝕜 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnit, upperUnit]

theorem star_upperUnit : star (upperUnit 𝕜) = lowerUnit 𝕜 := by
  rw [← star_lowerUnit, star_star]

theorem star_parityUnit : star (parityUnit 𝕜) = parityUnit 𝕜 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parityUnit]

theorem F_star : star (F 𝕜) = F 𝕜 := by
  have hl : star (tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜)) =
      tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜) := by
    rw [tensorMat_star, star_lowerUnit, star_lowerEntry]
  have hu : star (tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜)) =
      tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜) := by
    rw [tensorMat_star, star_upperUnit, star_upperEntry]
  have h : star (tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜) +
      tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜)) =
      star (tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜)) +
        star (tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜)) := by
    simp only [star_eq_adjoint, map_add]
  rw [F, h, hl, hu, add_comm]

theorem gamma_star : star (gamma 𝕜) = gamma 𝕜 := by
  rw [gamma, tensorMat_star, star_parityUnit, star_one]

theorem gamma_square : gamma 𝕜 * gamma 𝕜 = 1 := by
  have h : parityUnit 𝕜 * parityUnit 𝕜 = 1 := by
    simp [parityUnit, Matrix.one_fin_two]
  rw [gamma, tensorMat_mul, h, mul_one, tensorMat_one_one]

theorem gamma_F : gamma 𝕜 * F 𝕜 = -(F 𝕜 * gamma 𝕜) := by
  have hl : parityUnit 𝕜 * lowerUnit 𝕜 = -(lowerUnit 𝕜 * parityUnit 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parityUnit, lowerUnit]
  have hu : parityUnit 𝕜 * upperUnit 𝕜 = -(upperUnit 𝕜 * parityUnit 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parityUnit, upperUnit]
  rw [gamma, F, mul_add, add_mul, tensorMat_mul, tensorMat_mul, tensorMat_mul, tensorMat_mul, hl,
    hu, one_mul, one_mul, mul_one, mul_one, tensorMat_neg_left, tensorMat_neg_left, neg_add]

theorem F_square : F 𝕜 * F 𝕜 = 1 - tensorMat 𝕜 1 (qCoord 𝕜 1 zero_lt_one) := by
  have hll : lowerUnit 𝕜 * lowerUnit 𝕜 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerUnit]
  have huu : upperUnit 𝕜 * upperUnit 𝕜 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperUnit]
  have h1 : lowerUnit 𝕜 * upperUnit 𝕜 + upperUnit 𝕜 * lowerUnit 𝕜 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerUnit, upperUnit]
  rw [F, add_mul, mul_add, mul_add, tensorMat_mul, tensorMat_mul, tensorMat_mul, tensorMat_mul,
    hll, huu, tensorMat_zero_left, tensorMat_zero_left, zero_add, add_zero, lower_mul_upper,
    upper_mul_lower, ← tensorMat_add_left, h1, tensorMat_sub_right, tensorMat_one_one]

end Bost.KK.Bott11.Plane

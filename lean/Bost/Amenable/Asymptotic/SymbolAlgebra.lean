module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

namespace Bost.Asymptotic

variable {R : Type*} [CommRing R] [StarRing R]

def quaternionBlock (a b : R) : Matrix (Fin 2) (Fin 2) R := !![-star a, b; star b, a]

def quaternionFull (a b : R) : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) :=
  !![0, star (quaternionBlock a b); quaternionBlock a b, 0]

def quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) := !![1, 0; 0, -1]

def scalarBlocks (n : R) : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) :=
  !![!![n, 0; 0, n], 0; 0, !![n, 0; 0, n]]

theorem star_quaternionBlock (a b : R) :
    star (quaternionBlock a b) = !![-a, b; star b, star a] := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp [quaternionBlock]

theorem star_quaternionBlock_mul (a b : R) :
    star (quaternionBlock a b) * quaternionBlock a b =
      !![star a * a + star b * b, 0; 0, star a * a + star b * b] := by
  rw [star_quaternionBlock, quaternionBlock]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quaternionBlock_mul_star (a b : R) :
    quaternionBlock a b * star (quaternionBlock a b) =
      !![star a * a + star b * b, 0; 0, star a * a + star b * b] := by
  rw [star_quaternionBlock, quaternionBlock]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem star_quaternionFull (a b : R) : star (quaternionFull a b) = quaternionFull a b := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp [quaternionFull]

theorem quaternionFull_square (a b : R) :
    quaternionFull a b * quaternionFull a b = scalarBlocks (star a * a + star b * b) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [quaternionFull, scalarBlocks, Matrix.mul_apply, Fin.sum_univ_two,
      star_quaternionBlock_mul, quaternionBlock_mul_star]

theorem quaternionFull_square_sub_one (a b : R) :
    quaternionFull a b * quaternionFull a b - 1 =
      scalarBlocks (star a * a + star b * b - 1) := by
  rw [quaternionFull_square]
  refine Matrix.ext fun i j => Matrix.ext fun k l => ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [scalarBlocks]

theorem quaternionGrade_odd (a b : R) :
    quaternionGrade * quaternionFull a b = -(quaternionFull a b * quaternionGrade) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [quaternionGrade, quaternionFull, Matrix.mul_apply, Fin.sum_univ_two]

omit [StarRing R] in
theorem quaternionGrade_square :
    (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) * quaternionGrade =
      1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [quaternionGrade, Matrix.mul_apply, Fin.sum_univ_two]

theorem star_quaternionGrade :
    star (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) =
      quaternionGrade := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp [quaternionGrade]

end Bost.Asymptotic

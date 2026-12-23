module

public import Bost.KK.BottClifford

@[expose] public section

noncomputable section
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace
open Matrix ContinuousLinearMap

namespace Bost.KK.BottOscillator

open BottClifford BottMatrix

variable (𝕜 : Type) [RCLike 𝕜]

abbrev SpinPair := Spin × Spin
abbrev PairMat := Matrix SpinPair SpinPair 𝕜
abbrev SpinSpace := EuclideanSpace 𝕜 SpinPair

def conjMat (A : BottClifford.Mat 𝕜) : BottClifford.Mat 𝕜 := A.map star

theorem conjMat_mul (A B : BottClifford.Mat 𝕜) : conjMat 𝕜 (A*B) = conjMat 𝕜 A * conjMat 𝕜 B := by
  exact Matrix.map_mul (f := starRingEnd 𝕜)

theorem conjMat_star (A : BottClifford.Mat 𝕜) : star (conjMat 𝕜 A) = conjMat 𝕜 (star A) := by
  ext i j
  rfl

@[simp] theorem conjMat_one : conjMat 𝕜 1 = 1 := by
  ext i j
  simp [conjMat,Matrix.one_apply]

@[simp] theorem conjMat_neg (A : BottClifford.Mat 𝕜) : conjMat 𝕜 (-A) = -conjMat 𝕜 A := by
  ext i j
  simp [conjMat]

theorem kron_mul (A B C E : BottClifford.Mat 𝕜) : (A ⊗ₖ B) * (C ⊗ₖ E) = (A*C) ⊗ₖ (B*E) :=
  (Matrix.mul_kronecker_mul A C B E).symm

theorem kron_star (A B : BottClifford.Mat 𝕜) : star (A ⊗ₖ B) = star A ⊗ₖ star B :=
  Matrix.conjTranspose_kronecker _ _

@[simp] theorem kron_neg_left (A B : BottClifford.Mat 𝕜) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp

@[simp] theorem kron_neg_right (A B : BottClifford.Mat 𝕜) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp

def X (i : Fin 8) : PairMat 𝕜 := (1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 i

def Y (i : Fin 8) : PairMat 𝕜 := -(conjMat 𝕜 (D 𝕜 i) ⊗ₖ parity 𝕜)

def P : PairMat 𝕜 := conjMat 𝕜 (parity 𝕜) ⊗ₖ parity 𝕜

theorem X_star (i : Fin 8) : star (X 𝕜 i) = X 𝕜 i := by
  rw [X,kron_star,star_one,C_star]

theorem X_square (i : Fin 8) : X 𝕜 i * X 𝕜 i = 1 := by
  rw [X,kron_mul,one_mul,C_square,Matrix.one_kronecker_one]

theorem X_anticomm {i j : Fin 8} (h : i ≠ j) : X 𝕜 i * X 𝕜 j = -(X 𝕜 j * X 𝕜 i) := by
  rw [X,X,kron_mul,kron_mul,one_mul,C_anticomm 𝕜 h,kron_neg_right]

theorem J_star (i : Fin 8) : star (J 𝕜 i) = J 𝕜 i := by
  change star (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) = _
  rw [kron_star,conjMat_star,D_star,conjMat_neg,kron_neg_left,kron_neg_right,neg_neg]
  rfl

theorem J_square (i : Fin 8) : J 𝕜 i * J 𝕜 i = 1 := by
  change (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) = 1
  rw [kron_mul,← conjMat_mul,D_square,conjMat_neg,conjMat_one,kron_neg_left,kron_neg_right,neg_neg,Matrix.one_kronecker_one]

theorem J_commute (i j : Fin 8) : Commute (J 𝕜 i) (J 𝕜 j) := by
  by_cases hij : i=j
  · subst j; exact Commute.refl _
  change (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) * (conjMat 𝕜 (D 𝕜 j) ⊗ₖ D 𝕜 j) =
    (conjMat 𝕜 (D 𝕜 j) ⊗ₖ D 𝕜 j) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i)
  rw [kron_mul,kron_mul,← conjMat_mul,← conjMat_mul,D_anticomm 𝕜 hij,conjMat_neg,kron_neg_left,kron_neg_right,neg_neg]

theorem J_X_same (i : Fin 8) : J 𝕜 i * X 𝕜 i = -(X 𝕜 i * J 𝕜 i) := by
  change (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) * ((1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 i) =
    -(((1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 i) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i))
  rw [kron_mul,kron_mul,mul_one,one_mul,C_D_same,kron_neg_right,neg_neg]

theorem J_X_other {i j : Fin 8} (h : i ≠ j) : Commute (J 𝕜 i) (X 𝕜 j) := by
  change (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) * ((1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 j) =
    ((1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 j) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i)
  rw [kron_mul,kron_mul,mul_one,one_mul,(C_D_other 𝕜 h.symm).eq]

theorem Y_eq_XJ (i : Fin 8) : Y 𝕜 i = X 𝕜 i * J 𝕜 i := by
  change -(conjMat 𝕜 (D 𝕜 i) ⊗ₖ parity 𝕜) =
    ((1 : BottClifford.Mat 𝕜) ⊗ₖ C 𝕜 i) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i)
  rw [kron_mul,one_mul,D,← mul_assoc,C_parity,neg_mul,mul_assoc,C_square,mul_one,kron_neg_right]

theorem P_star : star (P 𝕜) = P 𝕜 := by
  rw [P,kron_star,conjMat_star,parity_star]

theorem P_square : P 𝕜 * P 𝕜 = 1 := by
  rw [P,kron_mul,← conjMat_mul,parity_square,conjMat_one,Matrix.one_kronecker_one]

theorem P_X (i : Fin 8) : P 𝕜 * X 𝕜 i = -(X 𝕜 i * P 𝕜) := by
  rw [P,X,kron_mul,kron_mul,mul_one,one_mul,parity_C,kron_neg_right]

theorem parity_D (i : Fin 8) : parity 𝕜 * D 𝕜 i = -(D 𝕜 i * parity 𝕜) := by
  rw [D,← mul_assoc,parity_square,one_mul,mul_assoc,C_parity,mul_neg,neg_neg,← mul_assoc,parity_square,one_mul]

theorem P_J (i : Fin 8) : Commute (P 𝕜) (J 𝕜 i) := by
  change (conjMat 𝕜 (parity 𝕜) ⊗ₖ parity 𝕜) * (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) = _
  change _ = (conjMat 𝕜 (D 𝕜 i) ⊗ₖ D 𝕜 i) * (conjMat 𝕜 (parity 𝕜) ⊗ₖ parity 𝕜)
  rw [kron_mul,kron_mul,← conjMat_mul,← conjMat_mul,parity_D,conjMat_neg,kron_neg_left,kron_neg_right,neg_neg]

theorem P_vec_one : (P 𝕜).mulVec (Matrix.vec (1 : BottClifford.Mat 𝕜)) = Matrix.vec 1 := by
  rw [P,conjMat,Matrix.kronecker_mulVec_vec]
  change Matrix.vec (parity 𝕜 * 1 * star (parity 𝕜)) = _
  rw [mul_one,parity_star,parity_square]

end Bost.KK.BottOscillator

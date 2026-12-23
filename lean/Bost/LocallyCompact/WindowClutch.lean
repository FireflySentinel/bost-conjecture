module

public import Bost.KDefs

@[expose] public section

noncomputable section
open scoped Matrix Matrix.Norms.Operator

namespace Bost.LocallyCompact

variable {𝕜 S ι : Type*} [CommRing 𝕜] [Ring S] [Algebra 𝕜 S] [Fintype ι] [DecidableEq ι]

def windowDiagonal (D : ι → 𝕜) : Matrix ι ι S := Matrix.diagonal (fun i => algebraMap 𝕜 S (D i))

def windowAffine (D : ι → 𝕜) (v : Matrix ι ι S) (y : 𝕜) : Matrix ι ι S :=
  1 + (y-1) • (windowDiagonal D * v)

def windowIdempotent (D : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜) :
    Matrix (Fin 2) (Fin 2) (Matrix ι ι S) :=
  clutch (windowAffine D v y) (windowAffine D v y')

theorem windowIdempotent_idempotent (D : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜) :
    windowIdempotent D v y y' * windowIdempotent D v y y' = windowIdempotent D v y y' :=
  clutch_idem _ _

def windowClutch (D H : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜) :
    Matrix (Fin 2) (Fin 2) (Matrix ι ι S) :=
  let T := windowDiagonal (S := S) H
  let P : Matrix (Fin 2) (Fin 2) (Matrix ι ι S) := !![1,0;0,0]
  let T₂ : Matrix (Fin 2) (Fin 2) (Matrix ι ι S) := Matrix.diagonal (fun _ => T)
  P + T₂ * (windowIdempotent D v y y' - P) * T₂

@[simp] theorem windowClutch_at_loop_base (D H : ι → 𝕜) (v : Matrix ι ι S) :
    windowClutch D H v 1 1 = !![1,0;0,0] := by
  simp only [windowClutch, windowIdempotent, windowAffine, sub_self, zero_smul, add_zero,
    clutch_one_one, Matrix.mul_zero, Matrix.zero_mul]

theorem windowClutch_entry (D H : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜)
    (a b : Fin 2) (i j : ι) :
    (windowClutch D H v y y' a b) i j =
      ((!![1,0;0,0] : Matrix (Fin 2) (Fin 2) (Matrix ι ι S)) a b) i j +
        (H i * H j) • ((windowIdempotent D v y y' a b -
          (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) (Matrix ι ι S)) a b) i j) := by
  have hTQ (Q : Matrix ι ι S) :
      (windowDiagonal (S := S) H * Q * windowDiagonal (S := S) H) i j =
        (H i * H j) • Q i j := by
    rw [windowDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Algebra.smul_def, map_mul,
      mul_assoc, ← Algebra.commutes (R := 𝕜) (A := S) (H j) (Q i j)]
    rw [← mul_assoc]
  unfold windowClutch
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, hTQ]
  rfl

theorem windowClutch_row_of_zero (D H : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜)
    (a b : Fin 2) (i j : ι) (h : H i = 0) :
    windowClutch D H v y y' a b i j =
      (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) (Matrix ι ι S)) a b i j := by
  rw [windowClutch_entry, h, zero_mul, zero_smul, add_zero]

theorem windowClutch_column_of_zero (D H : ι → 𝕜) (v : Matrix ι ι S) (y y' : 𝕜)
    (a b : Fin 2) (i j : ι) (h : H j = 0) :
    windowClutch D H v y y' a b i j =
      (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) (Matrix ι ι S)) a b i j := by
  rw [windowClutch_entry, h, mul_zero, zero_smul, add_zero]

theorem windowAffine_defect (v : Matrix ι ι S) (y y' : 𝕜) (hy : y*y' = 1) :
    windowAffine (fun _ => 1) v y * windowAffine (fun _ => 1) v y' - 1 =
      ((y-1)*(y'-1)) • (v*v-v) := by
  have hc : windowDiagonal (S := S) (fun _ : ι => (1 : 𝕜)) = 1 := by
    apply Matrix.ext
    intro i j
    simp [windowDiagonal, Matrix.one_apply, Matrix.diagonal_apply]
  have hs : (y-1)+(y'-1) = -((y-1)*(y'-1)) := by
    calc
      _ = y*y' - 1 - ((y-1)*(y'-1)) := by ring
      _ = _ := by rw [hy, sub_self, zero_sub]
  unfold windowAffine
  simp only [hc, one_mul, add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, mul_comm (y' - 1) (y - 1)]
  rw [show (1 + (y - 1) • v + ((y' - 1) • v + ((y - 1) * (y' - 1)) • (v * v))) - 1 =
      ((y-1) • v + (y'-1) • v) + ((y-1)*(y'-1)) • (v*v) by abel]
  rw [← add_smul, hs, neg_smul, smul_sub]
  abel

theorem windowClutch_of_cutoff_one (v : Matrix ι ι S) (hv : v*v = v)
    (H : ι → 𝕜) (y y' : 𝕜) (hy : y*y' = 1) :
    windowClutch (fun _ => 1) H v y y' = !![1,0;0,0] := by
  have h (a a' : 𝕜) (hunit : a*a' = 1) :
      windowAffine (fun _ => 1) v a * windowAffine (fun _ => 1) v a' = 1 := by
    apply sub_eq_zero.mp
    rw [windowAffine_defect v a a' hunit,hv,sub_self,smul_zero]
  unfold windowClutch windowIdempotent
  rw [clutch_inv (h y y' hy) (h y' y ((mul_comm y' y).trans hy))]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem wMat_reference_commutator {R : Type*} [Ring R] (a a' : R) :
    wMat a a' * (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) R) - !![1,0;0,0] * wMat a a' =
      !![0,1-a*a'; 1-a'*a,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_fin_two] <;> noncomm_ring

theorem clutch_sub_reference {R : Type*} [Ring R] (a a' : R) :
    clutch a a' - (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) R) =
      !![0,1-a*a'; 1-a'*a,0] * wInv a a' := by
  rw [← wMat_reference_commutator, sub_mul, Matrix.mul_assoc (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) R),
    wMat_mul_wInv, Matrix.mul_one, clutch]

end Bost.LocallyCompact

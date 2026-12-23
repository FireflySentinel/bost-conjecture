module

public import Bost.KDefs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Algebra.Algebra.Unitization

@[expose] public section

noncomputable section
open Matrix

namespace Bost.Analytic

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

def idealAlgebra (J : Ideal R) : NonUnitalSubalgebra 𝕜 R where
  carrier := J
  zero_mem' := J.zero_mem
  add_mem' := J.add_mem
  mul_mem' := fun {_ y} _ hy => J.mul_mem_left _ hy
  smul_mem' r x hx := by rw [Algebra.smul_def]; exact J.mul_mem_left _ hx

variable (J : Ideal R) [J.IsTwoSided]

abbrev ref (C : Type*) [Zero C] [One C] : Matrix (Fin 2) (Fin 2) C := !![1, 0; 0, 0]

section MatrixNormalization

variable {ι : Type*} (p : Matrix ι ι R) (r : Matrix ι ι 𝕜)
    (h : ∀ i j, p i j - algebraMap 𝕜 R (r i j) ∈ J)

def normalizedIdealMatrix : Matrix ι ι (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J)) :=
  fun i j => ⟨r i j, ⟨p i j - algebraMap 𝕜 R (r i j), h i j⟩⟩

omit [J.IsTwoSided] in
theorem normalizedIdealMatrix_scalar :
    (normalizedIdealMatrix J p r h).map (Unitization.fstHom 𝕜 _) = r := rfl

omit [J.IsTwoSided] in
theorem normalizedIdealMatrix_ambient :
    (normalizedIdealMatrix J p r h).map
      (Unitization.lift (NonUnitalSubalgebraClass.subtype (idealAlgebra (𝕜 := 𝕜) J))) = p := by
  apply Matrix.ext
  intro i j
  change algebraMap 𝕜 R (r i j) + (p i j - algebraMap 𝕜 R (r i j)) = p i j
  rw [add_comm, sub_add_cancel]

omit [J.IsTwoSided] in
theorem normalizedIdealMatrix_idem [Fintype ι] (hp : p * p = p) (hr : r * r = r) :
    normalizedIdealMatrix J p r h * normalizedIdealMatrix J p r h = normalizedIdealMatrix J p r h := by
  classical
  let P := normalizedIdealMatrix J p r h
  let f := Unitization.fstHom 𝕜 (idealAlgebra (𝕜 := 𝕜) J)
  let q := Unitization.lift (NonUnitalSubalgebraClass.subtype (idealAlgebra (𝕜 := 𝕜) J))
  have hf : (P * P).map f = P.map f := by
    change f.toRingHom.mapMatrix (P * P) = f.toRingHom.mapMatrix P
    rw [map_mul]
    exact hr
  have hq : (P * P).map q = P.map q := by
    change q.toRingHom.mapMatrix (P * P) = q.toRingHom.mapMatrix P
    rw [map_mul]
    change P.map q * P.map q = P.map q
    rw [normalizedIdealMatrix_ambient J p r h, hp]
  show P * P = P
  apply Matrix.ext
  intro i j
  apply Unitization.ext
  · exact congrArg (fun m : Matrix _ _ 𝕜 => m i j) hf
  · have hh := congrArg (fun m : Matrix _ _ R => m i j) hq
    change algebraMap 𝕜 R ((P * P) i j).fst + (((P * P) i j).snd : R) =
      algebraMap 𝕜 R (P i j).fst + ((P i j).snd : R) at hh
    have hhf : ((P * P) i j).fst = (P i j).fst := congrArg (fun m : Matrix _ _ 𝕜 => m i j) hf
    rw [hhf] at hh
    exact Subtype.ext (add_left_cancel hh)

end MatrixNormalization

structure NormalizedIdealProjection {ι : Type*} [Fintype ι]
    (J : Ideal R) (r : Matrix ι ι 𝕜) where
  val : Matrix ι ι (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J))
  idem : val * val = val
  scalar : val.map (Unitization.fstHom 𝕜 _) = r

theorem clutch_diff_mem (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) (i j : Fin 2) :
    (clutch a b - ref R) i j ∈ J := by
  let q := Ideal.Quotient.mk J
  have h₁ : q a * q b = 1 := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hab
    simpa only [map_sub, map_mul, map_one, sub_eq_zero] using h
  have h₂ : q b * q a = 1 := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hba
    simpa only [map_sub, map_mul, map_one, sub_eq_zero] using h
  have hh : (clutch a b).map q = ref (R ⧸ J) := (clutch_map q a b).trans (clutch_inv h₁ h₂)
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  change q ((clutch a b) i j - (ref R) i j) = 0
  rw [map_sub, show q ((clutch a b) i j) = ref (R ⧸ J) i j from congrArg (fun p : Matrix _ _ _ => p i j) hh]
  fin_cases i <;> fin_cases j <;> simp [ref]

theorem clutch_reference_entry (i j : Fin 2) : algebraMap 𝕜 R (ref 𝕜 i j) = ref R i j := by
  fin_cases i <;> fin_cases j <;> simp [ref]

def idealClutchProjection (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) :
    Matrix (Fin 2) (Fin 2) (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J)) :=
  normalizedIdealMatrix J (clutch a b) (ref 𝕜) (fun i j => by
    rw [clutch_reference_entry]
    exact clutch_diff_mem J a b hab hba i j)

theorem idealClutchProjection_scalar (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) :
    (idealClutchProjection (𝕜 := 𝕜) J a b hab hba).map (Unitization.fstHom 𝕜 _) = ref 𝕜 := rfl

theorem idealClutchProjection_ambient (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) :
    (idealClutchProjection (𝕜 := 𝕜) J a b hab hba).map
      (Unitization.lift (NonUnitalSubalgebraClass.subtype (idealAlgebra (𝕜 := 𝕜) J))) = clutch a b :=
  normalizedIdealMatrix_ambient J (clutch a b) (ref 𝕜) _

theorem idealClutchProjection_idem (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) :
    let P := idealClutchProjection (𝕜 := 𝕜) J a b hab hba
    P * P = P :=
  normalizedIdealMatrix_idem J (clutch a b) (ref 𝕜) _ (clutch_idem _ _) diag10_idem

def idealFredholmProjection (a b : R) (hab : a * b - 1 ∈ J) (hba : b * a - 1 ∈ J) :
    NormalizedIdealProjection J (ref 𝕜) :=
  ⟨idealClutchProjection J a b hab hba, idealClutchProjection_idem J a b hab hba,
    idealClutchProjection_scalar J a b hab hba⟩

def compressedOperator (e T : R) : R := e * T * e + (1 - e)

theorem compressedOperator_square_sub_mem (e T : R) (he : e * e = e)
    (hcomm : e * T - T * e ∈ J) (hsq : (T * T - 1) * e ∈ J) :
    compressedOperator e T * compressedOperator e T - 1 ∈ J := by
  have h₁ : (e * T * e) * (1 - e) = 0 := by
    rw [mul_sub, mul_one, mul_assoc (e*T) e e, he, sub_self]
  have h₂ : (1 - e) * (e * T * e) = 0 := by
    rw [← mul_assoc, ← mul_assoc, sub_mul, one_mul, he, sub_self, zero_mul, zero_mul]
  have h₃ : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  have h₄ : (e * T * e) * (e * T * e) = e * T * e * T * e := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (e*T) e e, he]
  have hf : compressedOperator e T * compressedOperator e T - 1 =
      e * T * (e * T - T * e) * e + e * ((T * T - 1) * e) := by
    rw [compressedOperator, add_mul, mul_add, mul_add, h₁, h₂, h₃, h₄, add_zero, zero_add]
    simp only [mul_sub, sub_mul, one_mul, mul_assoc, he]
    abel
  rw [hf]
  exact J.add_mem (J.mul_mem_right _ (J.mul_mem_left _ hcomm)) (J.mul_mem_left _ hsq)

end Bost.Analytic

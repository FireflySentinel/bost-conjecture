module

public import Bost.Amenable.Asymptotic.SlotMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

noncomputable section
open Matrix Complex
open scoped Kronecker

namespace Bost.Asymptotic

open Analytic

abbrev CliffordIndex := Fin 2 × Fin 2

def pauliOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

def pauliThree : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def cliffordGamma : Fin 4 → Matrix CliffordIndex CliffordIndex ℂ :=
  ![pauliOne ⊗ₖ pauliOne, (-pauliTwo) ⊗ₖ 1, pauliOne ⊗ₖ (-pauliTwo), pauliOne ⊗ₖ pauliThree]

def cliffordSource : Fin 4 → Matrix CliffordIndex CliffordIndex ℂ :=
  ![pauliOne ⊗ₖ 1, (-pauliTwo) ⊗ₖ 1, pauliThree ⊗ₖ pauliOne, pauliThree ⊗ₖ (-pauliTwo)]

def cliffordGrade : Matrix CliffordIndex CliffordIndex ℂ := pauliThree ⊗ₖ 1

def sourceGrade : Matrix CliffordIndex CliffordIndex ℂ := pauliThree ⊗ₖ pauliThree

def cliffordRoot : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem cliffordRoot_sq : cliffordRoot * cliffordRoot = 2⁻¹ := by
  rw [cliffordRoot, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_inv, ofReal_ofNat]

theorem star_cliffordRoot : star cliffordRoot = cliffordRoot := conj_ofReal _

def cliffordBasis : Matrix CliffordIndex CliffordIndex ℂ :=
  cliffordRoot • Matrix.of fun p q =>
    (![![![![1, 0], ![0, -I]], ![![1, 0], ![0, I]]],
      ![![![0, I], ![1, 0]], ![![0, -I], ![1, 0]]]] : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
      p.1 p.2 q.1 q.2

theorem pauliOne_sq : pauliOne * pauliOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliOne, mul_apply]

theorem pauliTwo_sq : pauliTwo * pauliTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliTwo, mul_apply]

theorem pauliThree_sq : pauliThree * pauliThree = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliThree, mul_apply]

theorem pauli_one_two : pauliOne * pauliTwo = -(pauliTwo * pauliOne) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliOne, pauliTwo, mul_apply]

theorem pauli_one_three : pauliOne * pauliThree = -(pauliThree * pauliOne) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliOne, pauliThree, mul_apply]

theorem pauli_two_three : pauliTwo * pauliThree = -(pauliThree * pauliTwo) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliTwo, pauliThree, mul_apply]

theorem pauliOne_star : pauliOneᴴ = pauliOne := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliOne]

theorem pauliTwo_star : pauliTwoᴴ = pauliTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliTwo]

theorem pauliThree_star : pauliThreeᴴ = pauliThree := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliThree]

theorem cliffordGamma_sq (k : Fin 4) : cliffordGamma k * cliffordGamma k = 1 := by
  fin_cases k <;>
    simp [cliffordGamma, ← mul_kronecker_mul, pauliOne_sq, pauliTwo_sq, pauliThree_sq]

theorem cliffordGamma_anticommute (k l : Fin 4) (h : k ≠ l) :
    cliffordGamma l * cliffordGamma k = -(cliffordGamma k * cliffordGamma l) := by
  have h12 : pauliTwo * pauliOne = -(pauliOne * pauliTwo) := by rw [pauli_one_two, neg_neg]
  have h13 : pauliThree * pauliOne = -(pauliOne * pauliThree) := by rw [pauli_one_three, neg_neg]
  have h23 : pauliThree * pauliTwo = -(pauliTwo * pauliThree) := by rw [pauli_two_three, neg_neg]
  have hl (a b : Matrix (Fin 2) (Fin 2) ℂ) : (-a) ⊗ₖ b = -(a ⊗ₖ b) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul]
  have hr (a b : Matrix (Fin 2) (Fin 2) ℂ) : a ⊗ₖ (-b) = -(a ⊗ₖ b) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.neg_apply, mul_neg]
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl h
    | simp [cliffordGamma, hl, hr, ← mul_kronecker_mul, pauliOne_sq, h12, h13, h23]

theorem cliffordGamma_star (k : Fin 4) : (cliffordGamma k)ᴴ = cliffordGamma k := by
  fin_cases k <;>
    simp [cliffordGamma, conjTranspose_kronecker, pauliOne_star, pauliTwo_star, pauliThree_star]

theorem cliffordGrade_anticommute (k : Fin 4) :
    cliffordGrade * cliffordGamma k = -(cliffordGamma k * cliffordGrade) := by
  have h13 : pauliThree * pauliOne = -(pauliOne * pauliThree) := by rw [pauli_one_three, neg_neg]
  have h23 : pauliThree * pauliTwo = -(pauliTwo * pauliThree) := by rw [pauli_two_three, neg_neg]
  have hl (a b : Matrix (Fin 2) (Fin 2) ℂ) : (-a) ⊗ₖ b = -(a ⊗ₖ b) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul]
  have hr (a b : Matrix (Fin 2) (Fin 2) ℂ) : a ⊗ₖ (-b) = -(a ⊗ₖ b) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.neg_apply, mul_neg]
  fin_cases k <;>
    simp [cliffordGrade, cliffordGamma, hl, hr, ← mul_kronecker_mul, h13, h23]

theorem cliffordBasis_star_mul : cliffordBasisᴴ * cliffordBasis = 1 := by
  rw [cliffordBasis, conjTranspose_smul, smul_mul_smul_comm, star_cliffordRoot, cliffordRoot_sq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply] <;> norm_num

theorem cliffordGamma_mul_basis (k : Fin 4) :
    cliffordGamma k * cliffordBasis = cliffordBasis * cliffordSource k := by
  rw [cliffordBasis, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg (cliffordRoot • ·) ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cliffordGamma, cliffordSource, pauliOne, pauliTwo, pauliThree, mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cliffordGrade_mul_basis :
    cliffordGrade * cliffordBasis = cliffordBasis * sourceGrade := by
  rw [cliffordBasis, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg (cliffordRoot • ·) ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cliffordGrade, sourceGrade, pauliThree, mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

namespace Slots

variable {C : Type*} [NonUnitalCStarAlgebra C] {W Z : HilbertModule ℂ C}
  (s : Slots W Z CliffordIndex)

def clifford (x : Fin 4 → W.adjointable) : Z.adjointable :=
  ∑ k, s.lift (x k) * s.scalarMatrix (cliffordGamma k)

theorem gamma_sq (k : Fin 4) :
    s.scalarMatrix (cliffordGamma k) * s.scalarMatrix (cliffordGamma k) = 1 := by
  rw [← map_mul, cliffordGamma_sq, map_one]

theorem gamma_anticommute (k l : Fin 4) (h : k ≠ l) :
    s.scalarMatrix (cliffordGamma l) * s.scalarMatrix (cliffordGamma k) =
      -(s.scalarMatrix (cliffordGamma k) * s.scalarMatrix (cliffordGamma l)) := by
  rw [← map_mul, cliffordGamma_anticommute k l h, map_neg, map_mul]

theorem clifford_mul (x y : Fin 4 → W.adjointable) :
    s.clifford x * s.clifford y = ∑ k, ∑ l, s.lift (x k * y l) *
      (s.scalarMatrix (cliffordGamma k) * s.scalarMatrix (cliffordGamma l)) := by
  rw [clifford, clifford, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, mul_assoc, ← mul_assoc (s.scalarMatrix _), ← s.lift_scalarMatrix_comm, mul_assoc,
    ← mul_assoc]

theorem clifford_anticommutator (x y : Fin 4 → W.adjointable) :
    s.clifford x * s.clifford y + s.clifford y * s.clifford x =
      s.lift (∑ k, (x k * y k + y k * x k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, s.lift (x k * y l - y l * x k) *
          (s.scalarMatrix (cliffordGamma k) * s.scalarMatrix (cliffordGamma l)) := by
  have hyx : s.clifford y * s.clifford x = ∑ k, ∑ l, s.lift (y l * x k) *
      (s.scalarMatrix (cliffordGamma l) * s.scalarMatrix (cliffordGamma k)) := by
    rw [clifford_mul]
    exact Finset.sum_comm
  rw [clifford_mul, hyx, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), s.gamma_sq,
    mul_one, mul_one, ← map_add]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  rw [s.gamma_anticommute k l (Finset.ne_of_mem_erase hl).symm, mul_neg, ← sub_eq_add_neg,
    ← sub_mul, ← map_sub]

theorem clifford_anticommutator_mem (x y : Fin 4 → W.adjointable)
    (h : ∀ k l, k ≠ l → (x k * y l - y l * x k).val ∈ W.compactOperators) :
    (s.clifford x * s.clifford y + s.clifford y * s.clifford x -
      s.lift (∑ k, (x k * y k + y k * x k))).val ∈ Z.compactOperators := by
  rw [clifford_anticommutator, add_sub_cancel_left]
  have hs (t : Finset (Fin 4)) (T : Fin 4 → Z.adjointable) (hT : ∀ i ∈ t, (T i).val ∈ Z.compactOperators) :
      (∑ i ∈ t, T i).val ∈ Z.compactOperators := by
    change Z.adjointable.val.toLinearMap (∑ i ∈ t, T i) ∈ _
    rw [map_sum]
    exact Z.compactOperators.sum_mem hT
  refine hs _ _ fun k _ => hs _ _ fun l hl => ?_
  exact Z.mul_adjointable_mem_compact _
    (s.lift_mem_compact (h k l (Finset.ne_of_mem_erase hl).symm))

theorem clifford_star (x : Fin 4 → W.adjointable) (h : ∀ k, star (x k) = x k) :
    star (s.clifford x) = s.clifford x := by
  rw [clifford, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, ← map_star, ← map_star, star_eq_conjTranspose, cliffordGamma_star, h,
    ← s.lift_scalarMatrix_comm]

theorem clifford_grade (x : Fin 4 → W.adjointable) :
    s.scalarMatrix cliffordGrade * s.clifford x =
      -(s.clifford x * s.scalarMatrix cliffordGrade) := by
  rw [clifford, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← s.lift_scalarMatrix_comm, mul_assoc, ← map_mul, cliffordGrade_anticommute,
    map_neg, map_mul, mul_neg, mul_assoc]

theorem comp_clifford (x : Fin 4 → W.adjointable) (p : CliffordIndex) (z : Z.V) :
    s.comp p ((s.clifford x).val z) =
      ∑ k, (x k).val (∑ q, cliffordGamma k p q • s.comp q z) := by
  have h : (s.clifford x).val z =
      ∑ k, (s.lift (x k)).val ((s.scalarMatrix (cliffordGamma k)).val z) := by
    have e : (s.clifford x).val =
        ∑ k, (s.lift (x k) * s.scalarMatrix (cliffordGamma k)).val :=
      map_sum Z.adjointable.val (fun k => s.lift (x k) * s.scalarMatrix (cliffordGamma k))
        Finset.univ
    rw [e, _root_.sum_apply]
    rfl
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [s.comp_lift, s.comp_scalarMatrix]

end Slots

end Bost.Asymptotic

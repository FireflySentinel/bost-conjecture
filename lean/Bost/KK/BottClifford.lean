module

public import Bost.KK.BottMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section
open scoped Matrix.Norms.L2Operator Kronecker
open Finset

namespace Bost.KK.BottClifford

open BottMatrix

variable (𝕜 : Type) [RCLike 𝕜]

abbrev Spin := Fin 2 × Fin 8

abbrev Mat := Matrix Spin Spin 𝕜

def cliffLinear (x : Fin 8 → ℝ) : Mat 𝕜 :=
  Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜 !![0,star (linear 𝕜 x);linear 𝕜 x,0]

theorem cliffLinear_star (x : Fin 8 → ℝ) : star (cliffLinear 𝕜 x) = cliffLinear 𝕜 x := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [cliffLinear,Matrix.star_apply,Matrix.compRingEquiv_apply]

theorem cliffLinear_square (x : Fin 8 → ℝ) : cliffLinear 𝕜 x * cliffLinear 𝕜 x = (radiusSq x : 𝕜) • 1 := by
  rw [cliffLinear, ← map_mul, Matrix.mul_fin_two]
  simp only [zero_mul,mul_zero,zero_add,add_zero,linear_mul_star,star_linear_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a = b <;> simp [Matrix.compRingEquiv_apply,h]
  all_goals rw [RCLike.real_smul_eq_coe_mul,mul_one]

theorem parity_cliffLinear (x : Fin 8 → ℝ) :
    parity 𝕜 * cliffLinear 𝕜 x = -(cliffLinear 𝕜 x * parity 𝕜) := by
  let e := Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜
  let P : Matrix (Fin 2) (Fin 2) (Matrix (Fin 8) (Fin 8) 𝕜) := !![1,0;0,-1]
  let F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 8) (Fin 8) 𝕜) := !![0,star (linear 𝕜 x);linear 𝕜 x,0]
  change e P * e F = -(e F * e P)
  rw [← e.map_mul,← e.map_mul,← e.map_neg]
  apply congrArg e
  simp [P,F]

theorem linearReal_add (x y : Fin 8 → ℝ) : linearReal (x+y) = linearReal x + linearReal y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linearReal,Bott.oct,add_comm]

theorem cliffLinear_add (x y : Fin 8 → ℝ) : cliffLinear 𝕜 (x+y) = cliffLinear 𝕜 x + cliffLinear 𝕜 y := by
  have h : linear 𝕜 (x+y) = linear 𝕜 x + linear 𝕜 y := by
    ext i j
    simp [linear,linearReal_add]
  rw [cliffLinear,cliffLinear,cliffLinear,h,star_add,← map_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem cliffLinear_anticomm (x y : Fin 8 → ℝ) :
    cliffLinear 𝕜 x * cliffLinear 𝕜 y + cliffLinear 𝕜 y * cliffLinear 𝕜 x =
      ((2 * ∑ i, x i * y i : ℝ) : 𝕜) • 1 := by
  have h := cliffLinear_square 𝕜 (x+y)
  rw [cliffLinear_add, add_mul, mul_add, mul_add, cliffLinear_square, cliffLinear_square] at h
  have hr : radiusSq (x+y) = radiusSq x + radiusSq y + 2 * ∑ i, x i * y i := by
    unfold radiusSq
    simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,Finset.mul_sum]
    ring_nf
  rw [hr,RCLike.ofReal_add,RCLike.ofReal_add,add_smul,add_smul] at h
  exact add_left_cancel (by
    calc (radiusSq x : 𝕜) • 1 + (radiusSq y : 𝕜) • 1 +
        (cliffLinear 𝕜 x * cliffLinear 𝕜 y + cliffLinear 𝕜 y * cliffLinear 𝕜 x) =
        _ := by simpa only [← h] using (show _ = _ by abel)
      _ = _ := h)

def coordinate (i : Fin 8) : Fin 8 → ℝ := Pi.single i 1

theorem coordinate_radius (i : Fin 8) : radiusSq (coordinate i) = 1 := by
  unfold radiusSq coordinate
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem coordinate_orthogonal {i j : Fin 8} (h : i ≠ j) :
    ∑ k, coordinate i k * coordinate j k = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k
    simp [coordinate,Pi.single_eq_of_ne h]
  · simp [coordinate,Pi.single_eq_of_ne hk]

def C (i : Fin 8) : Mat 𝕜 := cliffLinear 𝕜 (coordinate i)

def D (i : Fin 8) : Mat 𝕜 := parity 𝕜 * C 𝕜 i

theorem C_star (i : Fin 8) : star (C 𝕜 i) = C 𝕜 i := cliffLinear_star 𝕜 _

theorem C_square (i : Fin 8) : C 𝕜 i * C 𝕜 i = 1 := by
  rw [C,cliffLinear_square,coordinate_radius,RCLike.ofReal_one,one_smul]

theorem C_anticomm {i j : Fin 8} (h : i ≠ j) :
    C 𝕜 i * C 𝕜 j = -(C 𝕜 j * C 𝕜 i) := by
  have he := cliffLinear_anticomm 𝕜 (coordinate i) (coordinate j)
  rw [coordinate_orthogonal h,mul_zero,RCLike.ofReal_zero,zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem parity_C (i : Fin 8) : parity 𝕜 * C 𝕜 i = -(C 𝕜 i * parity 𝕜) := parity_cliffLinear 𝕜 _

theorem C_parity (i : Fin 8) : C 𝕜 i * parity 𝕜 = -(parity 𝕜 * C 𝕜 i) := by
  have h := congrArg Neg.neg (parity_C 𝕜 i)
  rw [neg_neg] at h
  exact h.symm

theorem D_star (i : Fin 8) : star (D 𝕜 i) = -(D 𝕜 i) := by
  rw [D,star_mul,C_star,parity_star,C_parity]

theorem D_square (i : Fin 8) : D 𝕜 i * D 𝕜 i = -1 := by
  rw [D,← mul_assoc, mul_assoc (parity 𝕜), C_parity, mul_neg, neg_mul,
    ← mul_assoc, parity_square, one_mul,C_square]

theorem C_D_same (i : Fin 8) : C 𝕜 i * D 𝕜 i = -(D 𝕜 i * C 𝕜 i) := by
  rw [D,← mul_assoc,C_parity,neg_mul]

theorem C_D_other {i j : Fin 8} (h : i ≠ j) : Commute (C 𝕜 i) (D 𝕜 j) := by
  change C 𝕜 i * (parity 𝕜 * C 𝕜 j) = (parity 𝕜 * C 𝕜 j) * C 𝕜 i
  rw [← mul_assoc,C_parity,neg_mul,mul_assoc,C_anticomm 𝕜 h,mul_neg,neg_neg,← mul_assoc]

theorem D_anticomm {i j : Fin 8} (h : i ≠ j) :
    D 𝕜 i * D 𝕜 j = -(D 𝕜 j * D 𝕜 i) := by
  change (parity 𝕜 * C 𝕜 i) * D 𝕜 j = -(D 𝕜 j * (parity 𝕜 * C 𝕜 i))
  have hpar : parity 𝕜 * D 𝕜 j = -(D 𝕜 j * parity 𝕜) := by
    rw [D,← mul_assoc,parity_square,one_mul,mul_assoc,C_parity,mul_neg,neg_neg,← mul_assoc,parity_square,one_mul]
  rw [mul_assoc,(C_D_other 𝕜 h).eq,← mul_assoc,hpar,neg_mul,mul_assoc]

theorem D_unitary (i : Fin 8) : star (D 𝕜 i) * D 𝕜 i = 1 := by
  rw [D_star,neg_mul,D_square,neg_neg]

def listWord (l : List (Fin 8)) : Mat 𝕜 := (l.map (D 𝕜)).prod

theorem listWord_nil : listWord 𝕜 [] = 1 := rfl

theorem listWord_cons (i : Fin 8) (l : List (Fin 8)) :
    listWord 𝕜 (i :: l) = D 𝕜 i * listWord 𝕜 l := rfl

theorem listWord_unitary (l : List (Fin 8)) :
    star (listWord 𝕜 l) * listWord 𝕜 l = 1 := by
  induction l with
  | nil => simp [listWord_nil]
  | cons i l ih =>
    rw [listWord_cons,star_mul,mul_assoc,← mul_assoc (star (D 𝕜 i)),D_unitary,one_mul,ih]

def conjugate (j : Fin 8) (A : Mat 𝕜) : Mat 𝕜 := C 𝕜 j * A * C 𝕜 j

theorem conjugate_mul (j : Fin 8) (A B : Mat 𝕜) :
    conjugate 𝕜 j (A * B) = conjugate 𝕜 j A * conjugate 𝕜 j B := by
  unfold conjugate
  simp only [mul_assoc,← mul_assoc (C 𝕜 j) (C 𝕜 j),C_square,one_mul]

theorem conjugate_D (j i : Fin 8) :
    conjugate 𝕜 j (D 𝕜 i) = if j = i then -D 𝕜 i else D 𝕜 i := by
  by_cases h : j = i
  · subst i
    rw [ite_eq_left rfl,conjugate,C_D_same,neg_mul,mul_assoc,C_square,mul_one]
  · rw [ite_eq_right h,conjugate,(C_D_other 𝕜 h).eq,mul_assoc,C_square,mul_one]

theorem conjugate_neg (j : Fin 8) (A : Mat 𝕜) :
    conjugate 𝕜 j (-A) = -conjugate 𝕜 j A := by
  simp [conjugate]

theorem conjugate_star (j : Fin 8) (A : Mat 𝕜) :
    conjugate 𝕜 j (star A) = star (conjugate 𝕜 j A) := by
  simp [conjugate,star_mul,C_star,mul_assoc]

theorem conjugate_trace (j : Fin 8) (A : Mat 𝕜) :
    Matrix.trace (conjugate 𝕜 j A) = Matrix.trace A := by
  rw [conjugate,Matrix.trace_mul_comm,← mul_assoc,C_square,one_mul]

theorem conjugate_listWord (j : Fin 8) (l : List (Fin 8)) (h : l.Nodup) :
    conjugate 𝕜 j (listWord 𝕜 l) =
      if j ∈ l then -listWord 𝕜 l else listWord 𝕜 l := by
  induction l with
  | nil => simp [listWord_nil,conjugate,C_square]
  | cons i l ih =>
    have hi := List.nodup_cons.mp h
    rw [listWord_cons,conjugate_mul,conjugate_D,ih hi.2]
    by_cases hj : j = i
    · subst j
      simp [hi.1]
    · by_cases hm : j ∈ l
      · simp [hj,hm,mul_neg]
      · simp [hj,hm]

def word (s : Finset (Fin 8)) : Mat 𝕜 := listWord 𝕜 (s.sort (· ≤ ·))

theorem word_unitary (s : Finset (Fin 8)) : star (word 𝕜 s) * word 𝕜 s = 1 :=
  listWord_unitary 𝕜 _

theorem conjugate_word (j : Fin 8) (s : Finset (Fin 8)) :
    conjugate 𝕜 j (word 𝕜 s) = if j ∈ s then -word 𝕜 s else word 𝕜 s := by
  simpa only [word,Finset.mem_sort] using conjugate_listWord 𝕜 j (s.sort (· ≤ ·))
    (Finset.sort_nodup _ _)

theorem word_trace_ortho {s t : Finset (Fin 8)} (hst : s ≠ t) :
    Matrix.trace (star (word 𝕜 s) * word 𝕜 t) = 0 := by
  have hj : ∃ j, (j ∈ s ∧ j ∉ t) ∨ (j ∉ s ∧ j ∈ t) := by
    by_contra h
    push Not at h
    apply hst
    ext j
    constructor
    · exact (h j).1
    · exact fun ht => by_contra fun hs => (h j).2 hs ht
  obtain ⟨j,h | h⟩ := hj
  all_goals
    have he := conjugate_trace 𝕜 j (star (word 𝕜 s) * word 𝕜 t)
    rw [conjugate_mul,conjugate_star,conjugate_word,conjugate_word] at he
    simp [h.1,h.2,star_neg,neg_mul,mul_neg] at he
    linear_combination (-1 / 2 : 𝕜) * he

theorem word_linearIndependent : LinearIndependent 𝕜 (word 𝕜) := by
  rw [Fintype.linearIndependent_iff]
  intro g h k
  have he := congrArg (fun A : Mat 𝕜 => Matrix.trace (star (word 𝕜 k) * A)) h
  simp only [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_zero,Matrix.trace_zero] at he
  rw [Finset.sum_eq_single k] at he
  · rw [word_unitary,Matrix.trace_one] at he
    have hn : (Fintype.card Spin : 𝕜) ≠ 0 := by simp [Spin]
    exact (mul_eq_zero.mp he).resolve_right hn
  · intro j _ hj
    rw [word_trace_ortho 𝕜 (Ne.symm hj),mul_zero]
  · simp

def wordBasis : Module.Basis (Finset (Fin 8)) 𝕜 (Mat 𝕜) :=
  basisOfLinearIndependentOfCardEqFinrank (word_linearIndependent 𝕜) (by
    simp [Module.finrank_matrix,Spin])

theorem wordBasis_apply (s : Finset (Fin 8)) : wordBasis 𝕜 s = word 𝕜 s := by
  simp [wordBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem commute_listWord (A : Mat 𝕜) (h : ∀ i, Commute A (D 𝕜 i)) (l : List (Fin 8)) :
    Commute A (listWord 𝕜 l) := by
  induction l with
  | nil => simpa only [listWord_nil] using Commute.one_right A
  | cons i l ih =>
    rw [listWord_cons]
    exact (h i).mul_right ih

theorem commute_word (A : Mat 𝕜) (h : ∀ i, Commute A (D 𝕜 i)) (s : Finset (Fin 8)) :
    Commute A (word 𝕜 s) := commute_listWord 𝕜 A h _

theorem commute_all (A : Mat 𝕜) (h : ∀ i, Commute A (D 𝕜 i)) (B : Mat 𝕜) :
    Commute A B := by
  rw [← (wordBasis 𝕜).sum_repr B]
  change A * _ = _ * A
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul,Matrix.smul_mul,wordBasis_apply,(commute_word 𝕜 A h s).eq]

theorem commute_scalar (A : Mat 𝕜) (h : ∀ i, Commute A (D 𝕜 i)) :
    ∃ a : 𝕜, Matrix.scalar Spin a = A :=
  Matrix.mem_range_scalar_of_commute_single (fun _i _j _ => (commute_all 𝕜 A h _).symm)

omit [RCLike 𝕜] in
theorem vec_inj {A B : Mat 𝕜} (h : Matrix.vec A = Matrix.vec B) : A = B := by
  ext i j
  exact congrFun h (j,i)

def J (i : Fin 8) : Matrix (Spin × Spin) (Spin × Spin) 𝕜 :=
  (D 𝕜 i).map star ⊗ₖ D 𝕜 i

theorem J_mulVec_vec (i : Fin 8) (A : Mat 𝕜) :
    Matrix.mulVec (J 𝕜 i) (Matrix.vec A) = Matrix.vec (D 𝕜 i * A * star (D 𝕜 i)) := by
  rw [J,Matrix.kronecker_mulVec_vec]
  rfl

theorem J_fixed_iff (i : Fin 8) (A : Mat 𝕜) :
    Matrix.mulVec (J 𝕜 i) (Matrix.vec A) = Matrix.vec A ↔ Commute A (D 𝕜 i) := by
  rw [J_mulVec_vec]
  constructor
  · intro h
    have he := congrArg (fun B : Mat 𝕜 => B * D 𝕜 i) (vec_inj 𝕜 h)
    rw [mul_assoc, D_unitary, mul_one] at he
    exact he.symm
  · intro h
    rw [← h.eq, mul_assoc,D_star,mul_neg,D_square,neg_neg,mul_one]

theorem J_joint_fixed (A : Mat 𝕜) :
    (∀ i, Matrix.mulVec (J 𝕜 i) (Matrix.vec A) = Matrix.vec A) ↔
    ∃ a : 𝕜, Matrix.scalar Spin a = A := by
  constructor
  · intro h
    exact commute_scalar 𝕜 A (fun i => (J_fixed_iff 𝕜 i A).mp (h i))
  · rintro ⟨a,rfl⟩ i
    apply (J_fixed_iff 𝕜 i _).mpr
    exact Matrix.scalar_commute a (fun r => Commute.all a r) _

end Bost.KK.BottClifford

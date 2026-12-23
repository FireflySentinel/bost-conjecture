module

public import Bost.An.Finite.Mesh

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator ENNReal
namespace Bost.An.Rows

variable {S : Type} [Fintype S] [DecidableEq S]
    {A : Type*} [NormedRing A]

def spread (i : S) (a : A) : Matrix S S A := Matrix.of fun _ j => if j = i then a else 0

omit [Fintype S] in
@[simp] theorem spread_apply (i : S) (a : A) (j k : S) :
    spread i a j k = if k = i then a else 0 := rfl

theorem spread_mul_apply (i : S) (a : A) (P : Matrix S S A) (j k : S) :
    (spread i a * P) j k = a * P i k := by simp [Matrix.mul_apply,ite_mul]

@[simp] theorem spread_mul (i j : S) (a b : A) :
    spread i a * spread j b = spread j (a*b) := by
  ext k l; simp only [spread_mul_apply,spread_apply,mul_ite,mul_zero]

@[simp] theorem norm_spread (i : S) (a : A) : ‖spread i a‖ = ‖a‖ := by
  apply le_antisymm
  · exact Ell1.matrix_norm_le (norm_nonneg _) fun j => by simp [apply_ite norm]
  · simpa using Ell1.matrix_norm_entry_le (spread i a) i i

theorem norm_one_matrix (S : Type) [Fintype S] [DecidableEq S] (h : ‖(1:A)‖ ≤ 1) :
    ‖(1:Matrix S S A)‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  simpa [Matrix.one_apply,apply_ite norm] using h

def copyRow (i : S) (P : Matrix S S A) : Matrix S S A := Matrix.of fun _ k => P i k

omit [Fintype S] [DecidableEq S] [NormedRing A] in
@[simp] theorem copyRow_apply (i : S) (P : Matrix S S A) (j k : S) :
    copyRow i P j k = P i k := rfl

theorem copyRow_spread (i : S) (P : Matrix S S A) : copyRow i P = spread i 1 * P := by
  ext j k; simp [spread_mul_apply]

theorem copyRow_norm (i : S) (P : Matrix S S A) : ‖copyRow i P‖ ≤ ‖P‖ :=
  Ell1.matrix_norm_le (norm_nonneg _) fun _ => Ell1.matrix_row_sum_le P i

omit [Fintype S] [DecidableEq S] in
theorem copyRow_add (i : S) (P Q : Matrix S S A) :
    copyRow i (P+Q) = copyRow i P + copyRow i Q := rfl

omit [Fintype S] [DecidableEq S] in
theorem copyRow_smul [NormedAlgebra ℝ A] (i : S) (r : ℝ) (P : Matrix S S A) :
    copyRow i (r • P) = r • copyRow i P := rfl

theorem copyRow_left (i j : S) (P : Matrix S S A) (a : A) :
    spread i a * copyRow j P = spread j a * P := by
  rw [copyRow_spread,← mul_assoc,spread_mul,mul_one]

def collect (j : S) (T : S → Matrix S S A) : Matrix S S A :=
  Matrix.of fun i k => T i j k

omit [Fintype S] [DecidableEq S] [NormedRing A] in
@[simp] theorem collect_apply (j : S) (T : S → Matrix S S A) (i k : S) :
    collect j T i k = T i j k := rfl

theorem collect_norm (j : S) {T : S → Matrix S S A} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖T i‖ ≤ c) : ‖collect j T‖ ≤ c :=
  Ell1.matrix_norm_le hc fun i => (Ell1.matrix_row_sum_le (T i) j).trans (h i)

omit [Fintype S] [DecidableEq S] [NormedRing A] in
@[simp] theorem copyRow_collect (j : S) (T : S → Matrix S S A) (i : S) :
    copyRow i (collect j T) = copyRow j (T i) := rfl

def spreadL [NormedAlgebra ℝ A] (i : S) : A →L[ℝ] Matrix S S A :=
  LinearMap.mkContinuous ({toFun := spread i
                           map_add' := by
                             intro a b; ext j k
                             by_cases h : k=i <;> simp [h]
                           map_smul' := by
                             intro c a; ext j k
                             by_cases h : k=i <;> simp [h]} : A →ₗ[ℝ] Matrix S S A)
    1 (fun _ => by simp)

theorem spread_cont [NormedAlgebra ℝ A] (i : S) : Continuous (spread (A:=A) i) :=
  (spreadL i).continuous

theorem norm_sums_le {ι : Type*} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : Finset ι} {c : ι → ℝ} {f : ι → B} (hc : ∀ i, 0 ≤ c i)
    (ht : ∑ i ∈ u, c i = 1) {C : ℝ} (hf : ∀ i ∈ u, c i ≠ 0 → ‖f i‖ ≤ C) :
    ‖∑ i ∈ u, c i • f i‖ ≤ C := by
  calc
    _ ≤ ∑ i ∈ u, c i * C := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      by_cases h : c i = 0
      · simp [h]
      rw [norm_smul,Real.norm_of_nonneg (hc i)]
      exact mul_le_mul_of_nonneg_left (hf i hi h) (hc i)
    _ = C := by rw [← Finset.sum_mul,ht,one_mul]

end Bost.An.Rows

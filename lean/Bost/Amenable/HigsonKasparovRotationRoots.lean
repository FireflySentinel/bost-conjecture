module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open Filter Topology
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.Rotation

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q] (d : ℕ → Q)

def unit (N : ℕ) : Q := ∑ m ∈ Finset.range N, d m * d m

def weight (t : I) (n : ℕ) : Q :=
  (((t : ℝ) : ℂ) ^ n * (1 - ((t : ℝ) : ℂ))) • (1 - unit d n) +
    (((t : ℝ) : ℂ) ^ (n + 1)) • (d n * d n)

def root (t : I) (n : ℕ) : Q := CFC.sqrt (weight d t n)

omit [PartialOrder Q] [StarOrderedRing Q] in
theorem weight_difference (t : I) (n : ℕ) : weight d t n =
    (((t : ℝ) : ℂ) ^ n) • (1 - unit d n) -
      (((t : ℝ) : ℂ) ^ (n + 1)) • (1 - unit d (n + 1)) := by
  have h : unit d (n + 1) = unit d n + d n * d n := Finset.sum_range_succ _ _
  rw [weight, h, pow_succ]
  module

omit [PartialOrder Q] [StarOrderedRing Q] in
theorem sum_weight (t : I) (N : ℕ) : ∑ n ∈ Finset.range N, weight d t n =
    1 - (((t : ℝ) : ℂ) ^ N) • (1 - unit d N) := by
  have h0 : unit d 0 = 0 := by rw [unit, Finset.range_zero, Finset.sum_empty]
  simp only [weight_difference]
  rw [Finset.sum_range_sub' fun n => (((t : ℝ) : ℂ) ^ n) • (1 - unit d n)]
  rw [h0, pow_zero, one_smul, sub_zero]

theorem complex_smul_nonneg (r : ℝ) (hr : 0 ≤ r) (x : Q) (hx : 0 ≤ x) : 0 ≤ (r : ℂ) • x := by
  have h : (r : ℂ) • x =
      star (((Real.sqrt r : ℝ) : ℂ) • CFC.sqrt x) * (((Real.sqrt r : ℝ) : ℂ) • CFC.sqrt x) := by
    have hs : star (CFC.sqrt x) = CFC.sqrt x :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq
    rw [star_smul, hs, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      CFC.sqrt_mul_sqrt_self x hx, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [h]
  exact star_mul_self_nonneg _

variable (hd : ∀ n, IsSelfAdjoint (d n)) (hu : ∀ N, unit d N ≤ 1)

include hd in
theorem square_nonneg (n : ℕ) : 0 ≤ d n * d n := by
  have h1 := star_mul_self_nonneg (d n)
  rwa [(hd n).star_eq] at h1

include hd hu in
theorem weight_nonneg (t : I) (n : ℕ) : 0 ≤ weight d t n := by
  have ht : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr t.2.2
  have h1 : (((t : ℝ) : ℂ) ^ n * (1 - ((t : ℝ) : ℂ))) = (((t : ℝ) ^ n * (1 - t) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h2 : (((t : ℝ) : ℂ) ^ (n + 1)) = (((t : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [weight, h1, h2]
  exact add_nonneg
    (complex_smul_nonneg _ (mul_nonneg (pow_nonneg ht n) ht1) _ (sub_nonneg.mpr (hu n)))
    (complex_smul_nonneg _ (pow_nonneg ht _) _ (square_nonneg d hd n))

theorem root_selfAdjoint (t : I) (n : ℕ) : IsSelfAdjoint (root d t n) :=
  IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)

include hd hu in
theorem root_square (t : I) (n : ℕ) : root d t n * root d t n = weight d t n :=
  CFC.sqrt_mul_sqrt_self _ (weight_nonneg d hd hu t n)

include hd hu in
theorem continuous_root (n : ℕ) : Continuous fun t : I => root d t n := by
  have h : Continuous fun t : I => ((t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hw : Continuous fun t : I => weight d t n :=
    (((h.pow n).mul (continuous_const.sub h)).smul continuous_const).add
      ((h.pow (n + 1)).smul continuous_const)
  exact CFC.continuousOn_sqrt.comp_continuous hw fun t => weight_nonneg d hd hu t n

include hd hu in
theorem sum_root_square (t : I) (N : ℕ) :
    ∑ n ∈ Finset.range N, root d t n * root d t n =
      1 - (((t : ℝ) : ℂ) ^ N) • (1 - unit d N) := by
  simp only [root_square d hd hu]
  exact sum_weight d t N

include hd hu in
theorem sum_root_le (t : I) (s : Finset ℕ) : ∑ n ∈ s, root d t n * root d t n ≤ 1 := by
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ => ?_).trans ?_
  · rw [root_square d hd hu]
    exact weight_nonneg d hd hu t n
  rw [sum_root_square d hd hu]
  have h : (((t : ℝ) : ℂ) ^ N) = (((t : ℝ) ^ N : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h]
  exact sub_le_self 1 (complex_smul_nonneg _ (pow_nonneg t.2.1 N) _ (sub_nonneg.mpr (hu N)))

include hd hu in
theorem sum_root_tail (t : I) (N M : ℕ) (h : N ≤ M) :
    ∑ n ∈ Finset.Ico N M, root d t n * root d t n ≤ 1 - unit d N := by
  rw [Finset.sum_Ico_eq_sub _ h, sum_root_square d hd hu, sum_root_square d hd hu,
    sub_sub_sub_cancel_left]
  have hp (K : ℕ) : (((t : ℝ) : ℂ) ^ K) = (((t : ℝ) ^ K : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hp, hp]
  refine (sub_le_self _ (complex_smul_nonneg _ (pow_nonneg t.2.1 M) _
    (sub_nonneg.mpr (hu M)))).trans ?_
  have h1 : (1 - unit d N) - (((t : ℝ) ^ N : ℝ) : ℂ) • (1 - unit d N) =
      ((1 - (t : ℝ) ^ N : ℝ) : ℂ) • (1 - unit d N) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  refine sub_nonneg.mp ?_
  rw [h1]
  exact complex_smul_nonneg _ (sub_nonneg.mpr (pow_le_one₀ t.2.1 t.2.2)) _
    (sub_nonneg.mpr (hu N))

theorem root_zero_zero : root d 0 0 = 1 := by
  have h : weight d 0 0 = 1 := by
    have h0 : unit d 0 = 0 := by rw [unit, Finset.range_zero, Finset.sum_empty]
    rw [weight, h0]
    simp
  rw [root, h, CFC.sqrt_one]

theorem root_zero_succ (n : ℕ) : root d 0 (n + 1) = 0 := by
  have h : weight d 0 (n + 1) = 0 := by
    rw [weight]
    simp
  rw [root, h, CFC.sqrt_zero]

theorem root_one_of_nonneg (n : ℕ) (h : 0 ≤ d n) : root d 1 n = d n := by
  have h1 : weight d 1 n = d n * d n := by
    rw [weight]
    simp
  rw [root, h1, CFC.sqrt_mul_self _ h]

include hd in
theorem unit_le_one (N : ℕ) (h : ‖unit d N‖ ≤ 1) : unit d N ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Finset.sum_nonneg fun n _ => square_nonneg d hd n)).mp h

theorem exists_add_square {x y : Q} (h : x ≤ y) : ∃ S : Q, y = x + star S * S := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  exact ⟨S, by rw [← hS, add_sub_cancel]⟩

end Bost.Amenable.HigsonKasparov.Rotation

module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open Topology Set Filter
open scoped unitInterval

namespace Bost.Lafforgue

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A : R) (hA : ‖A‖ < 1)

def smallSimilarityStep (t : I) : Rˣ := Units.oneSub (-(t.val • A)) (by
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hA)

@[simp] theorem smallSimilarityStep_val (t : I) : (smallSimilarityStep A hA t).val=1+t.val • A := by
  rw [smallSimilarityStep,Units.val_oneSub,sub_neg_eq_add]

theorem continuous_smallSimilarityStep : Continuous (smallSimilarityStep A hA) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun t : I => (smallSimilarityStep A hA t).val
  simp only [smallSimilarityStep_val]
  exact continuous_const.add (continuous_subtype_val.smul continuous_const)

def smallSimilarity (n : ℕ) (t : I) : Rˣ := smallSimilarityStep A hA t ^ n

theorem continuous_smallSimilarity (n : ℕ) : Continuous (smallSimilarity A hA n) := (continuous_smallSimilarityStep A hA).pow n

theorem continuous_smallSimilarity_val (n : ℕ) : Continuous fun t => (smallSimilarity A hA n t).val := Units.continuous_val.comp (continuous_smallSimilarity A hA n)

theorem continuous_smallSimilarity_inv (n : ℕ) : Continuous fun t => (smallSimilarity A hA n t)⁻¹.val := Units.continuous_val.comp (continuous_smallSimilarity A hA n).inv

theorem smallSimilarity_val (n : ℕ) (t : I) : (smallSimilarity A hA n t).val=(1+t.val • A)^n := by
  change Units.val (smallSimilarityStep A hA t ^ n) = _
  induction n with
  | zero => rw [pow_zero,pow_zero,Units.val_one]
  | succ n ih => rw [pow_succ,pow_succ,Units.val_mul,ih,smallSimilarityStep_val]

theorem smallSimilarity_zero (n : ℕ) : smallSimilarity A hA n 0=1 := by
  apply Units.ext
  rw [smallSimilarity_val,show (0:I).val=0 from rfl,zero_smul,add_zero,one_pow,Units.val_one]

end Bost.Lafforgue

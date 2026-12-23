module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Star

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Filter Topology

def sqrtScal : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2) * (1 + sqrtScal n * sqrtScal n)

theorem sqrtScal_nonneg : ∀ n, 0 ≤ sqrtScal n
  | 0 => le_rfl
  | n + 1 => by
    have := sqrtScal_nonneg n
    simp only [sqrtScal]
    positivity

theorem sqrtScal_le_one : ∀ n, sqrtScal n ≤ 1
  | 0 => zero_le_one
  | n + 1 => by
    have h0 := sqrtScal_nonneg n
    have h1 := sqrtScal_le_one n
    simp only [sqrtScal]
    nlinarith

theorem sqrtScal_le_succ (n : ℕ) : sqrtScal n ≤ sqrtScal (n + 1) := by
  simp only [sqrtScal]
  nlinarith [sq_nonneg (1 - sqrtScal n)]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def sqrtSeq (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) • (x + sqrtSeq x n * sqrtSeq x n)

theorem commute_sqrtSeq {x c : R} (hc : Commute c x) : ∀ n, Commute c (sqrtSeq x n)
  | 0 => Commute.zero_right c
  | n + 1 => by
    have ih := commute_sqrtSeq hc n
    exact (hc.add_right (ih.mul_right ih)).smul_right _

theorem sqrtSeq_commute (x : R) (n m : ℕ) : Commute (sqrtSeq x n) (sqrtSeq x m) :=
  commute_sqrtSeq (commute_sqrtSeq (Commute.refl x) n).symm m

theorem isSelfAdjoint_sqrtSeq [StarRing R] [StarModule ℝ R] {x : R} (hx : IsSelfAdjoint x) :
    ∀ n, IsSelfAdjoint (sqrtSeq x n)
  | 0 => IsSelfAdjoint.zero R
  | n + 1 => by
    have ih := isSelfAdjoint_sqrtSeq hx n
    simp only [sqrtSeq, IsSelfAdjoint, star_smul, star_trivial, star_add, star_mul, ih.star_eq,
      hx.star_eq]

variable {x : R} (hx : ‖x‖ ≤ 1)
include hx

theorem norm_sqrtSeq_le : ∀ n, ‖sqrtSeq x n‖ ≤ sqrtScal n
  | 0 => by simp [sqrtSeq, sqrtScal]
  | n + 1 => by
    have ih := norm_sqrtSeq_le n
    simp only [sqrtSeq, sqrtScal, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    gcongr
    calc ‖x + sqrtSeq x n * sqrtSeq x n‖ ≤ ‖x‖ + ‖sqrtSeq x n‖ * ‖sqrtSeq x n‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 + sqrtScal n * sqrtScal n :=
          add_le_add hx (mul_le_mul ih ih (norm_nonneg _) (sqrtScal_nonneg n))

theorem norm_sqrtSeq_succ_sub : ∀ n, ‖sqrtSeq x (n + 1) - sqrtSeq x n‖ ≤
    sqrtScal (n + 1) - sqrtScal n
  | 0 => by
    simp only [sqrtSeq, sqrtScal, mul_zero, add_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    nlinarith [norm_nonneg x]
  | n + 1 => by
    have ih := norm_sqrtSeq_succ_sub n
    set a := sqrtSeq x (n + 1)
    set b := sqrtSeq x n
    have hab : Commute a b := sqrtSeq_commute x (n + 1) n
    have key : sqrtSeq x (n + 2) - a = (1 / 2 : ℝ) • ((a - b) * (a + b)) := by
      have h1 : (a - b) * (a + b) = a * a - b * b := by
        rw [sub_mul, mul_add, mul_add, hab.eq]
        abel
      rw [h1]
      show (1 / 2 : ℝ) • (x + a * a) - (1 / 2 : ℝ) • (x + b * b) = _
      rw [← smul_sub]
      congr 1
      abel
    rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have ha := norm_sqrtSeq_le hx (n + 1)
    have hb := norm_sqrtSeq_le hx n
    have hsub := sqrtScal_le_succ n
    have hb0 := sqrtScal_nonneg n
    have hab' : ‖a + b‖ ≤ sqrtScal (n + 1) + sqrtScal n := (norm_add_le _ _).trans (add_le_add ha hb)
    calc 1 / 2 * ‖(a - b) * (a + b)‖ ≤ 1 / 2 * (‖a - b‖ * ‖a + b‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 1 / 2 * ((sqrtScal (n + 1) - sqrtScal n) * (sqrtScal (n + 1) + sqrtScal n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ih hab' (norm_nonneg _) (sub_nonneg.mpr hsub))
            (by norm_num)
      _ = sqrtScal (n + 2) - sqrtScal (n + 1) := by
          simp only [sqrtScal]
          ring

omit hx in
theorem summable_sqrtScal_sub : Summable fun n => sqrtScal (n + 1) - sqrtScal n := by
  refine summable_of_sum_range_le (c := 1) (fun n => sub_nonneg.mpr (sqrtScal_le_succ n))
    fun n => ?_
  rw [Finset.sum_range_sub (f := sqrtScal)]
  simpa [sqrtScal] using sqrtScal_le_one n

theorem cauchySeq_sqrtSeq : CauchySeq (sqrtSeq x) :=
  cauchySeq_of_dist_le_of_summable _ (fun n => by
    rw [dist_comm, dist_eq_norm]
    exact norm_sqrtSeq_succ_sub hx n) summable_sqrtScal_sub

omit hx in
def sqrtLim (x : R) : R := limUnder atTop (sqrtSeq x)

variable [CompleteSpace R]

theorem tendsto_sqrtSeq : Tendsto (sqrtSeq x) atTop (𝓝 (sqrtLim x)) :=
  (cauchySeq_sqrtSeq hx).tendsto_limUnder

theorem sqrtLim_eq : sqrtLim x = (1 / 2 : ℝ) • (x + sqrtLim x * sqrtLim x) := by
  have h1 := (tendsto_sqrtSeq hx).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (1 / 2 : ℝ) • (x + sqrtSeq x n * sqrtSeq x n)) atTop
      (𝓝 ((1 / 2 : ℝ) • (x + sqrtLim x * sqrtLim x))) :=
    (tendsto_const_nhds.add ((tendsto_sqrtSeq hx).mul (tendsto_sqrtSeq hx))).const_smul _
  exact tendsto_nhds_unique h1 h2

theorem norm_sqrtLim_le : ‖sqrtLim x‖ ≤ 1 :=
  le_of_tendsto (tendsto_sqrtSeq hx).norm
    (Eventually.of_forall fun n => (norm_sqrtSeq_le hx n).trans (sqrtScal_le_one n))

theorem commute_sqrtLim {c : R} (hc : Commute c x) : Commute c (sqrtLim x) :=
  (isClosed_eq (f := fun y : R => c * y) (g := fun y : R => y * c) (by fun_prop)
    (by fun_prop)).mem_of_tendsto
    (tendsto_sqrtSeq hx) (Eventually.of_forall fun n => (commute_sqrtSeq hc n).eq)

theorem isSelfAdjoint_sqrtLim [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (hxs : IsSelfAdjoint x) : IsSelfAdjoint (sqrtLim x) :=
  (isClosed_eq continuous_star continuous_id).mem_of_tendsto (tendsto_sqrtSeq hx)
    (Eventually.of_forall fun n => (isSelfAdjoint_sqrtSeq hxs n).star_eq)

theorem one_sub_sqrtLim_mul_self :
    (1 - sqrtLim x) * (1 - sqrtLim x) = 1 - x := by
  set y := sqrtLim x
  have hy : y = (1 / 2 : ℝ) • (x + y * y) := sqrtLim_eq hx
  have h2 : y + y = x + y * y := by
    calc y + y = (2 : ℝ) • y := (two_smul ℝ y).symm
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • (x + y * y)) := congrArg ((2 : ℝ) • ·) hy
      _ = x + y * y := by rw [smul_smul]; norm_num
  have h3 : (1 - y) * (1 - y) = 1 - (y + y) + y * y := by noncomm_ring
  rw [h3, h2]
  abel

omit hx in
theorem exists_sqrt_of_norm_sub_le [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    {h : R} (hh : IsSelfAdjoint h) {c : ℝ} (hc0 : 0 < c)
    (hc : ‖algebraMap ℝ R c - h‖ ≤ c) :
    ∃ s : R, IsSelfAdjoint s ∧ s * s = h ∧ ‖algebraMap ℝ R (Real.sqrt c) - s‖ ≤ Real.sqrt c ∧
      ∀ d : R, Commute d h → Commute d s := by
  obtain ⟨x, hxdef⟩ : ∃ x : R, x = c⁻¹ • (algebraMap ℝ R c - h) := ⟨_, rfl⟩
  have hx : ‖x‖ ≤ 1 := by
    rw [hxdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc0.le), inv_mul_le_iff₀ hc0,
      mul_one]
    exact hc
  have hxs : IsSelfAdjoint x := by
    rw [hxdef]
    refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
    exact (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all c)).sub hh
  have h1x : 1 - x = c⁻¹ • h := by
    rw [hxdef, smul_sub, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc0.ne', map_one,
      sub_sub_cancel]
  have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  refine ⟨Real.sqrt c • (1 - sqrtLim x), ?_, ?_, ?_, ?_⟩
  · exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      ((IsSelfAdjoint.one R).sub (isSelfAdjoint_sqrtLim hx hxs))
  · rw [smul_mul_smul_comm, one_sub_sqrtLim_mul_self hx, h1x, hsc, smul_smul,
      mul_inv_cancel₀ hc0.ne', one_smul]
  · rw [smul_sub, Algebra.algebraMap_eq_smul_one, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg c)]
    calc Real.sqrt c * ‖sqrtLim x‖ ≤ Real.sqrt c * 1 := by
          gcongr; exact norm_sqrtLim_le hx
      _ = Real.sqrt c := mul_one _
  · intro d hd
    have hdx : Commute d x := by
      rw [hxdef]
      exact ((Algebra.commute_algebraMap_left c d).symm.sub_right hd).smul_right _
    exact ((Commute.one_right d).sub_right (commute_sqrtLim hx hdx)).smul_right _

end Bost.KK.RealCStar

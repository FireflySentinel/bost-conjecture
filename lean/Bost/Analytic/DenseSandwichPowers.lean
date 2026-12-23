module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic


variable {A D Z : Type*} [NormedRing A] [NormedRing D] [NormOneClass D]
    [TopologicalSpace Z] [CompactSpace Z]

private theorem norm_pow_succ_succ_le (φ : A →+* D) (x d : A) (C : ℝ) (hC : 0 ≤ C)
    (hSand : ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖) (n : ℕ) :
    ‖x ^ (n + 2)‖ ≤ C * ‖φ x‖ ^ n + (2 * ‖d‖ * ‖x - d‖ + ‖x - d‖ ^ 2) * ‖x ^ n‖ := by
  let e := x - d
  let X := x ^ n
  have h₀ : x ^ (n + 2) = d * (X * d) + (e * (X * d) + (d * (X * e) + e * (X * e))) := by
    rw [show n + 2 = 1 + n + 1 by omega, pow_add, pow_add, pow_one]
    dsimp only [X, e]
    noncomm_ring
  have h₁ : ‖d * (X * d)‖ ≤ C * ‖φ x‖ ^ n := by
    refine (hSand _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    dsimp only [X]
    rw [map_pow]
    exact norm_pow_le _ _
  have h₂ (a b : A) : ‖a * (X * b)‖ ≤ ‖a‖ * (‖X‖ * ‖b‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  rw [h₀]
  calc
    _ ≤ ‖d * (X * d)‖ + (‖e * (X * d)‖ + (‖d * (X * e)‖ + ‖e * (X * e)‖)) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
    _ ≤ C * ‖φ x‖ ^ n + (‖e‖ * (‖X‖ * ‖d‖) + (‖d‖ * (‖X‖ * ‖e‖) + ‖e‖ * (‖X‖ * ‖e‖))) :=
      add_le_add h₁ (add_le_add (h₂ e d) (add_le_add (h₂ d e) (h₂ e e)))
    _ = _ := by dsimp only [X, e]; ring

theorem exists_uniform_pow_le_of_dense_sandwich (φ : A →+* D)
    {S : Set A} (hs : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖)
    (a : Z → A) (ha : Continuous a) (hclosure : ∀ z, a z ∈ closure S)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) (hφ : ∀ z, ‖φ (a z)‖ ≤ s) :
    ∃ (C r : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ z (n : ℕ), ‖a z ^ n‖ ≤ C * r ^ n := by
  classical
  obtain ⟨B₀, hB₀⟩ := (isCompact_range ha.norm).bddAbove
  let B := max B₀ 1
  have hB : 1 ≤ B := le_max_right _ _
  have haB (z : Z) : ‖a z‖ ≤ B := (hB₀ ⟨z, rfl⟩).trans (le_max_left _ _)
  let r := (s + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hsr : s ≤ r := by dsimp [r]; linarith
  let ε := min 1 (r ^ 2 / (2 * (2 * B + 3)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεR : (2 * B + 3) * ε ≤ r ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  let U (d : S) : Set A := Metric.ball d.val ε
  have hU : range a ⊆ ⋃ d : S, U d := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hclosure z) ε hε
    exact mem_iUnion.mpr ⟨⟨d, hd⟩, Metric.mem_ball.mpr hdist⟩
  obtain ⟨F, hF⟩ := (isCompact_range ha).elim_finite_subcover U (fun _ => Metric.isOpen_ball) hU
  choose K hK hsand using (fun d : S => hs d.val d.property)
  let K₀ := ∑ d ∈ F, K d
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg (fun d _ => hK d)
  let C := max ‖(1 : A)‖ (max (B / r) (2 * K₀ / r ^ 2))
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have hCr : B ≤ C * r := (div_le_iff₀ hr).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hCK : 2 * K₀ ≤ C * r ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hr)).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, r, hC, hr.le, hr₁, fun z n => ?_⟩
  obtain ⟨d, hdF, hd⟩ := mem_iUnion₂.mp (hF ⟨z, rfl⟩)
  have hdε : ‖a z - d.val‖ ≤ ε := (dist_eq_norm _ _).symm.trans_le (Metric.mem_ball.mp hd).le
  have hdB : ‖d.val‖ ≤ B + 1 := calc
    _ ≤ ‖d.val - a z‖ + ‖a z‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [norm_sub_rev, add_comm]; exact add_le_add (haB z) (hdε.trans hε₁)
  have hKr : K d ≤ C * r ^ 2 / 2 := by
    have hk' : K d ≤ K₀ := Finset.single_le_sum (fun i _ => hK i) hdF
    linarith
  have he : 2 * ‖d.val‖ * ‖a z - d.val‖ + ‖a z - d.val‖ ^ 2 ≤ r ^ 2 / 2 := by
    refine le_trans ?_ hεR
    have hbd : ‖a z - d.val‖ ≤ 1 := hdε.trans hε₁
    have he₀ : ‖a z - d.val‖ ^ 2 ≤ ε := by
      rw [pow_two]
      exact (mul_le_of_le_one_left (norm_nonneg _) hbd).trans hdε
    have he₁ := mul_le_mul (mul_le_mul_of_nonneg_left hdB (by norm_num : (0 : ℝ) ≤ 2))
      hdε (norm_nonneg _) (by positivity : 0 ≤ 2 * (B + 1))
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, mul_one] using (le_max_left ‖(1 : A)‖ (max (B / r) (2 * K₀ / r ^ 2)))
  | one => simpa only [pow_one] using (haB z).trans hCr
  | more n hn _ =>
    have hpow : ‖φ (a z)‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) ((hφ z).trans hsr) _
    calc
      _ ≤ K d * ‖φ (a z)‖ ^ n + (2 * ‖d.val‖ * ‖a z - d.val‖ + ‖a z - d.val‖ ^ 2) * ‖a z ^ n‖ :=
        norm_pow_succ_succ_le φ (a z) d.val (K d) (hK d) (hsand d) n
      _ ≤ (C * r ^ 2 / 2) * r ^ n + (r ^ 2 / 2) * (C * r ^ n) := by
        exact add_le_add (mul_le_mul hKr hpow (by positivity) (by positivity))
          (mul_le_mul he hn (norm_nonneg _) (by positivity))
      _ = _ := by rw [pow_add]; ring

end Bost.Analytic

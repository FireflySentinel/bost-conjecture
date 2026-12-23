module

public import Bost.LocallyCompact.HaarRegularFiniteCompression
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open Set MeasureTheory WithLp
open scoped ENNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {G H I : Type*} [MeasurableSpace G] (μ : Measure G)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [CompleteSpace H]
    [Fintype I] (S : I → Set G) (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ∞)

local notation "V" => HaarL2 (H := H) μ
local notation "W" => PiLp 2 (fun _ : I => H)

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem indicatorConstLp_smul {T : Set G} (hT : MeasurableSet T) (hfinT : μ T ≠ ∞)
    (c : ℂ) (u : H) : indicatorConstLp 2 hT hfinT (c • u) = c • indicatorConstLp 2 hT hfinT u := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := hfinT) (c := c • u),
    indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := hfinT) (c := u),
    Lp.coeFn_smul c (indicatorConstLp 2 hT hfinT u)]
    with g hg hg' hsmul
  by_cases ht : g ∈ T
  · simp [hg, hg', hsmul, ht]
  · simp [hg, hg', hsmul, ht]

private theorem sq_norm_haarIndicatorSum (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (x : I → H) :
    ‖(∑ i, indicatorConstLp 2 (hS i) (hfin i) (x i) : V)‖ ^ 2 = ∑ i, μ.real (S i) * ‖x i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_haarIndicators μ S hS hfin hdisj]
  change Complex.reCLM (∑ i, μ.real (S i) • ⟪x i,x i⟫_ℂ) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change μ.real (S i) * RCLike.re ⟪x i,x i⟫_ℂ = _
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]

def haarIndicatorLinear : W →ₗ[ℂ] V where
  toFun x := ∑ i, indicatorConstLp 2 (hS i) (hfin i) (((Real.sqrt (μ.real (S i)))⁻¹ : ℝ) • x i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.add_apply, smul_add, indicatorConstLp_add]
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change indicatorConstLp 2 (hS i) (hfin i) (_ • (c • x i)) =
      c • indicatorConstLp 2 (hS i) (hfin i) (_ • x i)
    rw [smul_comm, indicatorConstLp_smul]

variable (hdisj : Pairwise fun i j => Disjoint (S i) (S j))

include hdisj in
theorem norm_haarIndicatorLinear_le (x : W) : ‖haarIndicatorLinear μ S hS hfin x‖ ≤ ‖x‖ := by
  suffices ‖haarIndicatorLinear μ S hS hfin x‖ ^ 2 ≤ ‖x‖ ^ 2 by
    nlinarith [norm_nonneg (haarIndicatorLinear μ S hS hfin x), norm_nonneg x]
  change ‖(∑ i, indicatorConstLp 2 (hS i) (hfin i) (((Real.sqrt (μ.real (S i)))⁻¹ : ℝ) • x i) : V)‖ ^ 2 ≤ _
  rw [sq_norm_haarIndicatorSum μ S hS hfin hdisj, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  let m := μ.real (S i)
  have hm : 0 ≤ m := measureReal_nonneg
  by_cases hm₀ : m = 0
  · change m * ‖((Real.sqrt m)⁻¹ : ℝ) • x i‖ ^ 2 ≤ _
    simp [hm₀]
  · change m * ‖((Real.sqrt m)⁻¹ : ℝ) • x i‖ ^ 2 ≤ ‖x i‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, ← mul_assoc,
      inv_pow, Real.sq_sqrt hm, mul_inv_cancel₀ hm₀, one_mul]

def haarIndicatorCompression : W →L[ℂ] V :=
  (haarIndicatorLinear μ S hS hfin).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact norm_haarIndicatorLinear_le μ S hS hfin hdisj x)

theorem haarIndicatorCompression_apply (x : W) :
    haarIndicatorCompression μ S hS hfin hdisj x =
      ∑ i, indicatorConstLp 2 (hS i) (hfin i) (((Real.sqrt (μ.real (S i)))⁻¹ : ℝ) • x i) := rfl

theorem norm_haarIndicatorCompression_le : ‖haarIndicatorCompression (H := H) μ S hS hfin hdisj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]
    exact norm_haarIndicatorLinear_le μ S hS hfin hdisj x)

include hdisj in
theorem norm_haarIndicatorCoordinates (x : I → H) :
    ‖toLp 2 (fun i => Real.sqrt (μ.real (S i)) • x i)‖ =
      ‖(∑ i, indicatorConstLp 2 (hS i) (hfin i) (x i) : V)‖ := by
  suffices ‖toLp 2 (fun i => Real.sqrt (μ.real (S i)) • x i)‖ ^ 2 =
    ‖(∑ i, indicatorConstLp 2 (hS i) (hfin i) (x i) : V)‖ ^ 2 by
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp this
  rw [PiLp.norm_sq_eq_of_L2, sq_norm_haarIndicatorSum μ S hS hfin hdisj]
  apply Finset.sum_congr rfl
  intro i _
  change ‖Real.sqrt (μ.real (S i)) • x i‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt measureReal_nonneg]

theorem haarIndicatorCompression_coordinates (x : I → H) :
    haarIndicatorCompression μ S hS hfin hdisj (toLp 2 (fun i => Real.sqrt (μ.real (S i)) • x i)) =
      ∑ i, indicatorConstLp 2 (hS i) (hfin i) (x i) := by
  rw [haarIndicatorCompression_apply]
  apply Finset.sum_congr rfl
  intro i _
  change indicatorConstLp 2 (hS i) (hfin i) ((Real.sqrt (μ.real (S i)))⁻¹ •
    (Real.sqrt (μ.real (S i)) • x i)) = _
  by_cases hi : μ.real (S i) = 0
  · have hz (u : H) : indicatorConstLp 2 (hS i) (hfin i) u = 0 := by
      rw [← norm_eq_zero, norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
      norm_num [hi]
    rw [hz, hz]
  · have hp : Real.sqrt (μ.real (S i)) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne measureReal_nonneg (Ne.symm hi))).ne'
    rw [smul_smul, inv_mul_cancel₀ hp, one_smul]

end Bost.LocallyCompact

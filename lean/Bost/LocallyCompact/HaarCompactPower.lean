module

public import Bost.LocallyCompact.HaarCompactSandwich
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private theorem compactHaarProbability_unique (μ ν : Measure G)
    [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsMulLeftInvariant ν] [IsProbabilityMeasure ν] : ν = μ := by
  have heq := isMulLeftInvariant_eq_smul ν μ
  have hone : (haarScalarFactor ν μ : ℝ≥0∞) = 1 := by
    have h := congrArg (fun m : Measure G => m Set.univ) heq
    simpa only [measure_univ, Measure.coe_nnreal_smul_apply, mul_one, eq_comm] using h
  exact heq.trans (by rw [ENNReal.coe_eq_one.mp hone, one_smul])

theorem compactHaarProbability_isMulRightInvariant (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    IsMulRightInvariant μ := by
  constructor
  intro g
  let ν := Measure.map (· * g) μ
  let : IsProbabilityMeasure ν := ⟨by
    rw [show ν = Measure.map (· * g) μ from rfl,
      Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact compactHaarProbability_unique μ ν

theorem compactHaarProbability_isInvInvariant (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    IsInvInvariant μ := by
  let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
  let : IsProbabilityMeasure μ.inv := ⟨by
    rw [Measure.inv_def, Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨compactHaarProbability_unique μ μ.inv⟩

variable {𝕜 A H : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

def compactHaarPositivePower (f : C(G, A)) : ℕ → C(G, A)
  | 0 => f
  | n + 1 => compactHaarConvolution α μ f (compactHaarPositivePower f n)

omit [T2Space G] [StarRing A] [CStarRing A] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem compactHaarPositivePower_integrated (f : C(G, A)) (n : ℕ) :
    (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ (compactHaarPositivePower α μ f n)) =
    ((haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)) ^ (n + 1) := by
  induction n with
  | zero => simp [compactHaarPositivePower]
  | succ n ih =>
    rw [compactHaarPositivePower, compactHaarClass_mul, map_mul, ih]
    exact (pow_succ' _ (n + 1)).symm

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem compactHaarPositivePower_class_commute (f : C(G, A)) (n : ℕ) :
    compactHaarClass α μ (compactHaarPositivePower α μ f n) * compactHaarClass α μ f =
      compactHaarClass α μ f * compactHaarClass α μ (compactHaarPositivePower α μ f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [compactHaarPositivePower, compactHaarClass_mul, mul_assoc, ih]

include hstar hiso in
theorem norm_compactHaarPositivePower_le (f : C(G, A)) (n : ℕ) :
    ‖compactHaarClass α μ (compactHaarPositivePower α μ f (n + 2))‖ ≤
      ‖f‖ ^ 2 * ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)‖ ^ (n + 1) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let g := compactHaarPositivePower α μ f n
  let R := (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ
  have hpower : compactHaarClass α μ (compactHaarPositivePower α μ f (n + 2)) =
      compactHaarClass α μ f * (compactHaarClass α μ g * compactHaarClass α μ f) := by
    change compactHaarClass α μ (compactHaarConvolution α μ f (compactHaarConvolution α μ f g)) = _
    simp only [compactHaarClass_mul]
    rw [compactHaarPositivePower_class_commute α μ f n]
  rw [hpower]
  calc
    _ ≤ ‖f‖ * ‖R (compactHaarClass α μ g)‖ * ‖f‖ := compactHaarClass_sandwich_norm_le α μ ρ hρ hstar hiso f g f
    _ = ‖f‖ * ‖R (compactHaarClass α μ f) ^ (n + 1)‖ * ‖f‖ := by rw [compactHaarPositivePower_integrated]
    _ ≤ ‖f‖ * ‖R (compactHaarClass α μ f)‖ ^ (n + 1) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n)) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end Bost.LocallyCompact

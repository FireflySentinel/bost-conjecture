module

public import Bost.Analytic.Unitization
public import Bost.LocallyCompact.HaarCompactPower

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.LocallyCompact


variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] in
theorem compactHaarPositivePower_include (f : C(G, A)) (n : ℕ) :
    (includeIdeal 𝕜 (compactHaarClass α μ f)) ^ (n + 1) =
    includeIdeal 𝕜 (compactHaarClass α μ (compactHaarPositivePower α μ f n)) := by
  induction n with
  | zero => rw [zero_add, pow_one, compactHaarPositivePower]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), ih, compactHaarPositivePower, compactHaarClass_mul, map_mul]

include hstar hiso in
theorem summable_norm_compactHaarGeometric (f : C(G, A))
    (hf : ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)‖ < 1) :
    Summable fun n : ℕ => ‖includeIdeal 𝕜 (compactHaarClass α μ f) ^ n‖ := by
  let r := ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)‖
  have hgeom : Summable fun n : ℕ => ‖f‖ ^ 2 * r ^ (n + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hf)).mul_left _
  have hbound (n : ℕ) : ‖includeIdeal 𝕜 (compactHaarClass α μ f) ^ (n + 3)‖ ≤ ‖f‖ ^ 2 * r ^ (n + 1) := by
    rw [show n + 3 = (n + 2) + 1 from rfl, compactHaarPositivePower_include, includeIdeal_norm]
    exact norm_compactHaarPositivePower_le α μ ρ hρ hstar hiso f n
  have hs : Summable fun n : ℕ => ‖includeIdeal 𝕜 (compactHaarClass α μ f) ^ (n + 3)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom
  exact (summable_nat_add_iff 3).mp hs

include hstar hiso in
theorem summable_compactHaarGeometric (f : C(G, A))
    (hf : ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)‖ < 1) :
    Summable fun n : ℕ => includeIdeal 𝕜 (compactHaarClass α μ f) ^ n :=
  (summable_norm_compactHaarGeometric α μ ρ hρ hstar hiso f hf).of_norm

include hstar hiso in
theorem isUnit_one_sub_compactHaarClass (f : C(G, A))
    (hf : ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ f)‖ < 1) :
    IsUnit (1 - includeIdeal 𝕜 (compactHaarClass α μ f)) := by
  let x := includeIdeal 𝕜 (compactHaarClass α μ f)
  have hs : Summable fun n : ℕ => x ^ n := summable_compactHaarGeometric α μ ρ hρ hstar hiso f hf
  exact ⟨⟨1 - x, ∑' n : ℕ, x ^ n, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩, rfl⟩

end Bost.LocallyCompact

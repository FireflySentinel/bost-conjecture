module

public import Bost.IdemFix
public import Bost.LocallyCompact.HaarCompactNeumann

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Bost.Analytic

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

local notation "U" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "J" => fun f : C(G, A) => includeIdeal 𝕜 (compactHaarClass α μ f)
local notation "λr" => CovariantRepresentation.integratedHaarAlgHom (haarRegularCovariant α μ ρ hρ) μ

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [μ.InnerRegularCompactLTTop] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem compactHaarClass_four_smul (f : C(G, A)) :
    compactHaarClass α μ ((4 : 𝕜) • f) = (4 : 𝕜) • compactHaarClass α μ f :=
  map_smul (ContinuousMap.toLp 1 μ 𝕜) (4 : 𝕜) f

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] in
private theorem include_compactHaarClass_four_smul (f : C(G, A)) :
    J ((4 : 𝕜) • f) = (4 : 𝕜) • J f := by
  dsimp only
  rw [compactHaarClass_four_smul, map_smul]

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
private theorem norm_regular_compactHaarClass_four_smul (f : C(G, A)) :
    ‖λr (compactHaarClass α μ ((4 : 𝕜) • f))‖ = 4 * ‖λr (compactHaarClass α μ f)‖ := by
  rw [compactHaarClass_four_smul, map_smul, norm_smul, RCLike.norm_ofNat]

include hstar hiso in
theorem summable_compactHaarIdemFix (a : U) (f : C(G, A)) (hf : a - a * a = J f)
    (hsmall : 4 * ‖λr (compactHaarClass α μ f)‖ < 1) :
    Summable fun n => ‖Bost.tc n • (a - a * a) ^ n‖ := by
  have hs := summable_norm_compactHaarGeometric α μ ρ hρ hstar hiso ((4 : 𝕜) • f)
    ((norm_regular_compactHaarClass_four_smul α μ ρ hρ f).trans_lt hsmall)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [show includeIdeal 𝕜 (compactHaarClass α μ ((4 : 𝕜) • f)) = (4 : 𝕜) • J f from
    include_compactHaarClass_four_smul α μ f, ← hf]
  exact Bost.norm_tc_term_le_scaled_pow (𝕜 := 𝕜) _ n

include hstar hiso in
theorem compactHaarIdemFix_mul_self (a : U) (f : C(G, A)) (hf : a - a * a = J f)
    (hsmall : 4 * ‖λr (compactHaarClass α μ f)‖ < 1) :
    Bost.idemFix a * Bost.idemFix a = Bost.idemFix a := by
  refine Bost.idemFix_mul_self_of_summable
    (summable_compactHaarIdemFix α μ ρ hρ hstar hiso a f hf hsmall) ?_
  have hs := summable_compactHaarGeometric α μ ρ hρ hstar hiso ((4 : 𝕜) • f)
    ((norm_regular_compactHaarClass_four_smul α μ ρ hρ f).trans_lt hsmall)
  simp only [show includeIdeal 𝕜 (compactHaarClass α μ ((4 : 𝕜) • f)) = (4 : 𝕜) • J f from
    include_compactHaarClass_four_smul α μ f, ← hf] at hs
  simpa only [← Nat.cast_ofNat (R := 𝕜) (n := 4), Nat.cast_smul_eq_nsmul] using hs

include hstar hiso in
theorem continuous_compactHaarIdemFix {Z : Type*} [TopologicalSpace Z] (a : Z → U)
    (ha : Continuous a) (f : Z → C(G, A)) (hf : ∀ z, a z - a z * a z = J (f z))
    (C r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hC : ∀ z, ‖f z‖ ≤ C) (hred : ∀ z, 4 * ‖λr (compactHaarClass α μ (f z))‖ ≤ r) :
    Continuous fun z => Bost.idemFix (a z) := by
  let v (z : Z) := a z - a z * a z
  have htail (n : ℕ) (z : Z) : ‖((4 : 𝕜) • v z) ^ (n + 3)‖ ≤ (4 * C) ^ 2 * r ^ (n + 1) := by
    let k := (4 : 𝕜) • f z
    have he : (4 : 𝕜) • v z = includeIdeal 𝕜 (compactHaarClass α μ k) :=
      (congrArg ((4 : 𝕜) • ·) (hf z)).trans (include_compactHaarClass_four_smul α μ (f z)).symm
    have hk : ‖k‖ ≤ 4 * C := by
      change ‖(4 : 𝕜) • f z‖ ≤ _
      rw [norm_smul, RCLike.norm_ofNat]
      gcongr
      exact hC z
    have hR : ‖λr (compactHaarClass α μ k)‖ ≤ r :=
      (norm_regular_compactHaarClass_four_smul α μ ρ hρ (f z)).trans_le (hred z)
    calc
      _ = ‖compactHaarClass α μ (compactHaarPositivePower α μ k (n + 2))‖ := by
        rw [he, show n + 3 = (n + 2) + 1 from rfl, compactHaarPositivePower_include, includeIdeal_norm]
      _ ≤ ‖k‖ ^ 2 * ‖λr (compactHaarClass α μ k)‖ ^ (n + 1) :=
        norm_compactHaarPositivePower_le α μ ρ hρ hstar hiso k n
      _ ≤ _ := by gcongr
  exact Bost.continuous_idemFix_of_norm_scaled_pow_tail_le (𝕜 := 𝕜) ha 3
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr')).mul_left _) htail

end Bost.LocallyCompact

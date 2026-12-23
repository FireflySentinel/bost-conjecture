module

public import Bost.IdemFix
public import Bost.LocallyCompact.HaarCompactMatrixPower
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact


variable {𝕜 G A H ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
    [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι C(G, A)
local notation "V" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "U" => Matrix ι ι V
local notation "J" => compactHaarMatrixUnitClass α μ
local notation "λr" => CovariantRepresentation.integratedHaarAlgHom (haarRegularCovariant α μ ρ hρ) μ
local notation "R" => fun f : F => Matrix.map (compactHaarMatrixClass α μ f) λr

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [Fintype ι]
    [DecidableEq ι] in
private theorem compactHaarMatrixUnitClass_four_smul (f : F) : J ((4 : 𝕜) • f) = (4 : 𝕜) • J f := by
  apply Matrix.ext
  intro i j
  let e := includeIdeal 𝕜 (I := HaarCrossedProduct α μ)
  exact (congrArg e (map_smul (ContinuousMap.toLp 1 μ 𝕜) (4 : 𝕜) (f i j))).trans
    (map_smul e (4 : 𝕜) (compactHaarClass α μ (f i j)))

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem norm_regularMatrix_four_smul (f : F) : ‖R ((4 : 𝕜) • f)‖ = 4 * ‖R f‖ := by
  have he : R ((4 : 𝕜) • f) = (4 : 𝕜) • R f := by
    apply Matrix.ext
    intro i j
    exact (congrArg λr (map_smul (ContinuousMap.toLp 1 μ 𝕜) (4 : 𝕜) (f i j))).trans (map_smul λr _ _)
  rw [he, norm_smul, RCLike.norm_ofNat]

include hstar hiso in
private theorem norm_scaled_matrix_defect_pow_le (a : U) (f : F) (hf : a - a * a = J f)
    (C : ℝ) (hC : 0 ≤ C) (hfC : ∀ i j, ‖f i j‖ ≤ C) (n : ℕ) :
    ‖((4 : 𝕜) • (a - a * a)) ^ (n + 3)‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * (4 * C) ^ 2 * (4 * ‖R f‖) ^ (n + 1) := by
  have hs : ∀ i j, ‖(((4 : 𝕜) • f) : F) i j‖ ≤ 4 * C := by
    intro i j
    change ‖(4 : 𝕜) • f i j‖ ≤ _
    rw [norm_smul, RCLike.norm_ofNat]
    gcongr
    exact hfC i j
  rw [hf, ← compactHaarMatrixUnitClass_four_smul α μ f, ← norm_regularMatrix_four_smul α μ ρ hρ f]
  exact norm_compactHaarMatrixPower_le α μ ρ hρ hstar hiso ((4 : 𝕜) • f) (4 * C) (by positivity) hs n

include hstar hiso in
theorem summable_compactHaarMatrixIdemFix (a : U) (f : F) (hf : a - a * a = J f)
    (C : ℝ) (hC : 0 ≤ C) (hfC : ∀ i j, ‖f i j‖ ≤ C) (hr : 4 * ‖R f‖ < 1) :
    Summable fun n => ‖Bost.tc n • (a - a * a) ^ n‖ := by
  apply (summable_nat_add_iff 3).mp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) hr)).mul_left
      ((Fintype.card ι : ℝ) ^ 3 * (4 * C) ^ 2))
  exact (Bost.norm_tc_term_le_scaled_pow (𝕜 := 𝕜) _ _).trans
    (norm_scaled_matrix_defect_pow_le α μ ρ hρ hstar hiso a f hf C hC hfC n)

include hstar hiso in
theorem continuous_compactHaarMatrixIdemFix {Z : Type*} [TopologicalSpace Z] (a : Z → U)
    (ha : Continuous a) (f : Z → F) (hf : ∀ z, a z - a z * a z = J (f z))
    (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hfC : ∀ z i j, ‖f z i j‖ ≤ C) (hred : ∀ z, 4 * ‖R (f z)‖ ≤ r) :
    Continuous (fun z => Bost.idemFix (a z)) ∧
      ∀ z, Bost.idemFix (a z) * Bost.idemFix (a z) = Bost.idemFix (a z) := by
  let : CompleteSpace U := inferInstanceAs (CompleteSpace (ι → ι → V))
  let w (n : ℕ) := (Fintype.card ι : ℝ) ^ 3 * (4 * C) ^ 2 * r ^ (n + 1)
  have hw : Summable w := ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr')).mul_left _
  have hpow (n : ℕ) (z : Z) : ‖((4 : 𝕜) • (a z - a z * a z)) ^ (n + 3)‖ ≤ w n :=
    (norm_scaled_matrix_defect_pow_le α μ ρ hρ hstar hiso (a z) (f z) (hf z) C hC (hfC z) n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hred z) _) (by positivity))
  refine ⟨Bost.continuous_idemFix_of_norm_scaled_pow_tail_le (𝕜 := 𝕜) ha 3 hw hpow, fun z => ?_⟩
  apply Bost.idemFix_mul_self_of_summable_scaled_pow (𝕜 := 𝕜)
  apply (summable_nat_add_iff 3).mp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hpow n z) hw

end Bost.LocallyCompact

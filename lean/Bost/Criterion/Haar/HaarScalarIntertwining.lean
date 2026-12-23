module

public import Bost.LocallyCompact.RegularRepresentation
public import Bost.KK.Existence.RealForm

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Criterion.Haar

open LocallyCompact KK.Existence


variable {G A B H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℝ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (ρ : A →ₙₐ[ℝ] (H →L[ℝ] H)) (σ : B →ₙₐ[ℂ] (K →L[ℂ] K))
    (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖) (hσ : ∀ b, ‖σ b‖ ≤ ‖b‖)
    (ι : A → B) (hι : ∀ g a, ι (α g a) = β g (ι a)) (J : H →L[ℝ] K)
    (hJ : ∀ a x, J (ρ a x) = σ (ι a) (J x))

local notation "R" => haarRegularCovariant α μ ρ hρ
local notation "S" => haarRegularCovariant β μ σ hσ
local notation "JL" => J.compLpL 2 μ
local notation "V" => HaarL2 (H := H) μ

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [CompleteSpace H]
    [CompleteSpace K] in
omit [InnerRegular μ] [SFinite μ] in
theorem haarScalarIntertwine_shift (g : G) (v : V) :
    JL (haarRegularShift (H := H) (𝕜 := ℝ) μ g v) = haarRegularShift (H := K) (𝕜 := ℂ) μ g (JL v) := by
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ) (haarRegularShift (H := H) (𝕜 := ℝ) μ g v),
    haarRegularShift_ae (H := H) (𝕜 := ℝ) μ g v,
    haarRegularShift_ae (H := K) (𝕜 := ℂ) μ g (JL v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (J.coeFn_compLpL (p := 2) (μ := μ) v)]
    with k hk₁ hk₂ hk₃ hk₄
  exact hk₁.trans ((congrArg J hk₂).trans ((hk₄).symm.trans hk₃.symm))

omit [T2Space G] [LocallyCompactSpace G] [CompleteSpace H] [CompleteSpace K] [μ.IsHaarMeasure] in
include hι hJ in
omit [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [InnerRegular μ] [SFinite μ] in
theorem haarScalarIntertwine_diagonal (a : A) (v : V) :
    JL (haarRegularDiagonal α μ ρ hρ a v) = haarRegularDiagonal β μ σ hσ (ι a) (JL v) := by
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ) (haarRegularDiagonal α μ ρ hρ a v),
    haarRegularDiagonal_ae α μ ρ hρ a v,
    haarRegularDiagonal_ae β μ σ hσ (ι a) (JL v),
    J.coeFn_compLpL (p := 2) (μ := μ) v] with g h₁ h₂ h₃ h₄
  calc
    _ = J (ρ (α g⁻¹ a) (v g)) := h₁.trans (congrArg J h₂)
    _ = σ (ι (α g⁻¹ a)) (J (v g)) := hJ _ _
    _ = _ := by rw [hι,← h₄]; exact h₃.symm

include hι hJ in
omit [InnerRegular μ] in
theorem haarScalarIntertwine_integrated
    (a : HaarCrossedProduct α μ) (b : HaarCrossedProduct β μ)
    (hab : (b : G → B) =ᵐ[μ] fun g => ι (a g)) (v : V) :
    JL ((R).integratedHaarAlgHom μ a v) = (S).integratedHaarAlgHom μ b (JL v) := by
  change JL (∫ g, (R).homogeneous g (a g) v ∂μ) = ∫ g, (S).homogeneous g (b g) (JL v) ∂μ
  rw [← (J.compLpL 2 μ).integral_comp_comm ((R).integrable_homogeneous_apply μ a.integrable v)]
  apply integral_congr_ae
  filter_upwards [hab] with g hg
  change JL (haarRegularDiagonal α μ ρ hρ (a g) (haarRegularShift (H := H) (𝕜 := ℝ) μ g v)) =
      haarRegularDiagonal β μ σ hσ (b g) (haarRegularShift (H := K) (𝕜 := ℂ) μ g (JL v))
  rw [haarScalarIntertwine_diagonal μ ρ σ hρ hσ ι hι J hJ,
    haarScalarIntertwine_shift μ J, hg]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G] [CompleteSpace H] [CompleteSpace K]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem haarIntertwiningLp_norm (h : ∀ x, ‖J x‖ = ‖x‖) (v : V) : ‖JL v‖ = ‖v‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le
  · filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ) v] with g hg
    rw [hg,h]
  · filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ) v] with g hg
    rw [hg,h]

end Bost.Criterion.Haar

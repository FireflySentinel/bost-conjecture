module

public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G A B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "ρA" => ρ.comp φ
local notation "hA" => NonUnitalStarAlgHom.norm_apply_le (ρA)
local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "R" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA)
local notation "S" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)
local notation "V" => HaarL2 (H := H) μ
local notation "R₀" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA) (map_star (ρA))


def leftMultiplierL1 (L : A →L[ℂ] A) (a : HaarCrossedProduct α μ) : HaarCrossedProduct α μ :=
  HaarCrossedProduct.ofIntegrable (fun g => L (a g)) (L.integrable_comp a.integrable)

include hφ in
omit [T2Space G] [LocallyCompactSpace G] [IsScalarTower ℝ ℂ H] [α.PreservesStar] [β.PreservesStar] [μ.InnerRegular] [SFinite μ] in
private theorem regularLeftMultiplier_homogeneous (b : B) (L : A →L[ℂ] A)
    (hL : ∀ a, φ (L a) = b * φ a) (g : G) (a : A) (v : V) :
    (R).homogeneous g (L a) v = (S).representation b ((R).homogeneous g a v) := by
  have h₁ := DFunLike.congr_fun (regularDiagonal_restrict μ φ hφ ρ (L a)) ((R).group g v)
  have h₂ := DFunLike.congr_fun (regularDiagonal_restrict μ φ hφ ρ a) ((R).group g v)
  change (R).representation (L a) ((R).group g v) =
    (S).representation b ((R).representation a ((R).group g v))
  rw [h₁,h₂,hL,map_mul]
  rfl

include hφ in
omit [α.PreservesStar] [β.PreservesStar] [μ.InnerRegular] in
theorem regularLeftMultiplier_integrated (b : B) (L : A →L[ℂ] A)
    (hL : ∀ a, φ (L a) = b * φ a) (a : HaarCrossedProduct α μ) :
    (R).integratedHaarAlgHom μ (leftMultiplierL1 μ L a) =
      (S).representation b * (R).integratedHaarAlgHom μ a := by
  let D := (S).representation b
  apply ContinuousLinearMap.ext
  intro v
  let f := leftMultiplierL1 μ L a
  change (∫ g, (R).homogeneous g (f g) v ∂μ) = D (∫ g, (R).homogeneous g (a g) v ∂μ)
  rw [← D.integral_comp_comm ((R).integrable_homogeneous_apply μ a.integrable v)]
  apply integral_congr_ae
  filter_upwards [HaarCrossedProduct.coe_ofIntegrable (α := α) (fun g => L (a g)) (L.integrable_comp a.integrable)] with g hg
  change f g = L (a g) at hg
  rw [hg]
  exact regularLeftMultiplier_homogeneous μ φ hφ ρ b L hL g (a g) v

include hφ in
omit [β.PreservesStar] in
theorem regularLeftMultiplier_mem (b : B) (L : A →L[ℂ] A)
    (hL : ∀ a, φ (L a) = b * φ a) {T : V →L[ℂ] V} (hT : T ∈ R₀) :
    (S).representation b * T ∈ R₀ := by
  let S' : Set (V →L[ℂ] V) := R₀
  let Q (T : V →L[ℂ] V) := (S).representation b * T
  have hQ : Continuous Q := continuous_const.mul continuous_id
  have hs : IsClosed (Q ⁻¹' S') := (show IsClosed S' from isClosed_closure).preimage hQ
  apply closure_minimal _ hs hT
  rintro _ ⟨a,rfl⟩
  change (S).representation b * (R).integratedHaarAlgHom μ a ∈ R₀
  rw [← regularLeftMultiplier_integrated μ φ hφ ρ b L hL]
  exact subset_closure (mem_range_self _)

end Bost.LocallyCompact

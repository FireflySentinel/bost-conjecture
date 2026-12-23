module

public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

section LeftInvariant

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))
    (hi : Isometry φ) (hJ : ∀ (b : B) (a : A), ∃ c : A, φ c = b * φ a)

local notation "Φ" => HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom
  (continuous_nonUnitalCStarHom φ) hφ

private def mixedKernel (f : G → B) (a : G → A) (z : G × G) : A :=
  Classical.choose (hJ (f z.1) (α z.1 (a (z.1⁻¹ * z.2))))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [α.StronglyContinuous] [β.StronglyContinuous] in
include hφ in
private theorem mixedKernel_map (f : G → B) (a : G → A) (z : G × G) :
    φ (mixedKernel (α := α) φ hJ f a z) = convolutionKernel β f (φ ∘ a) z :=
  (Classical.choose_spec (hJ (f z.1) (α z.1 (a (z.1⁻¹ * z.2))))).trans (by
    change f z.1 * φ (α z.1 (a (z.1⁻¹ * z.2))) = f z.1 * β z.1 (φ (a (z.1⁻¹ * z.2)))
    rw [hφ])

include hφ hi in
omit [α.StronglyContinuous] in
private theorem integrable_mixedKernel {f : G → B} {a : G → A}
    (hf : Integrable f μ) (ha : Integrable (φ ∘ a) μ) :
    Integrable (mixedKernel (α := α) φ hJ f a) (μ.prod μ) := by
  apply (hi.lipschitzWith.integrable_comp_iff_of_antilipschitz hi.antilipschitzWith (map_zero φ)).mp
  have h := integrable_convolutionKernel β μ hf ha
  exact h.congr (ae_of_all _ fun z => (mixedKernel_map φ hφ hJ f a z).symm)

include hi hJ in
theorem exists_haarIdeal_mul (f : HaarCrossedProduct β μ) (a : HaarCrossedProduct α μ) :
    ∃ c : HaarCrossedProduct α μ, Φ c = f * Φ a := by
  let φL : A →L[ℂ] B :=
    { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ, cont := hi.continuous }
  let M := mixedKernel (α := α) φ hJ (⇑f) (⇑a)
  have ha : Integrable (φ ∘ (⇑a)) μ := φL.integrable_comp a.integrable
  have hM := integrable_mixedKernel μ φ hφ hi hJ f.integrable ha
  let k : G → A := fun g => ∫ h, M (h,g) ∂μ
  have hk : Integrable k μ := hM.integral_prod_right
  let c : HaarCrossedProduct α μ := HaarCrossedProduct.ofIntegrable k hk
  refine ⟨c,HaarCrossedProduct.ext ?_⟩
  have hc : (Φ c : G → B) =ᵐ[μ] fun g => φ (k g) :=
    (HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ c).trans
      ((HaarCrossedProduct.coe_ofIntegrable k hk).fun_comp φ)
  have hleft : (fun g => φ (k g)) =ᵐ[μ] twistedConvolution β μ (⇑f) (φ ∘ (⇑a)) := by
    filter_upwards [hM.prod_left_ae] with g hg
    change φL (∫ h, M (h,g) ∂μ) = ∫ h, convolutionKernel β (⇑f) (φ ∘ (⇑a)) (h,g) ∂μ
    rw [← φL.integral_comp_comm hg]
    exact integral_congr_ae (ae_of_all _ fun h => mixedKernel_map φ hφ hJ (⇑f) (⇑a) (h,g))
  have hright := twistedConvolution_congr β μ (ae_eq_refl (⇑f))
    (HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ a)
  exact hc.trans (hleft.trans (hright.symm.trans (HaarCrossedProduct.coe_mul f (Φ a)).symm))

end LeftInvariant

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))
    (hi : Isometry φ) (hJ : ∀ (b : B) (a : A), ∃ c : A, φ c = b * φ a)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    [T2Space G] [LocallyCompactSpace G] [InnerRegular μ]
    [α.PreservesStar] [β.PreservesStar]
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "ρA" => ρ.comp φ
local notation "hA" => NonUnitalStarAlgHom.norm_apply_le (ρA)
local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "R" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA)
local notation "S" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)
local notation "V" => HaarL2 (H := H) μ
local notation "R₀" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA) (map_star (ρA))
local notation "S₀" => reducedHaarStarSubalgebra β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB) (map_star ρ)

include hφ hi hJ in
theorem regularHaarIdeal_mul_mem {x y : V →L[ℂ] V} (hx : x ∈ S₀) (hy : y ∈ R₀) :
    x*y ∈ R₀ := by
  have hclosed : IsClosed (R₀ : Set (V →L[ℂ] V)) := isClosed_closure
  apply closure_minimal _ (hclosed.preimage (continuous_id.mul continuous_const)) hx
  rintro _ ⟨f,rfl⟩
  apply closure_minimal _ (hclosed.preimage (continuous_const.mul continuous_id)) hy
  rintro _ ⟨a,rfl⟩
  obtain ⟨c,hc⟩ := exists_haarIdeal_mul μ φ hφ hi hJ f a
  change (S).integratedHaarAlgHom μ f * (R).integratedHaarAlgHom μ a ∈ R₀
  rw [regularIntegrated_mapCoefficients μ φ hφ ρ a, ← map_mul, ← hc,
    ← regularIntegrated_mapCoefficients μ φ hφ ρ c]
  exact subset_closure (mem_range_self c)

end Bost.LocallyCompact

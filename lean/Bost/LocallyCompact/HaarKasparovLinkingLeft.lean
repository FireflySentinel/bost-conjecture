module

public import Bost.LocallyCompact.HaarKasparovLeftModule
public import Bost.LocallyCompact.HaarRegularNormIndependence

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E
local notation "D" => c.E.linkingModule
local notation "K" => c.E.linkingModule.CompactEndomorphismAlgebra
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => c.E.linkingModule.compactAction
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ι" => EquivariantHilbertModule.compactEndomorphismsInclusion c.E.linkingModule
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => regularHaarRepresentation λ₁ μ (ρ)
local notation "π" => c.toKasparovCycle.haarLeftLinkingCoefficient


private def includedCreation : (E).hilbert.V →L[ℂ] Y :=
  ({ toFun := (ι), map_add' := map_add (ι), map_smul' := map_smul (ι) } : K →ₗ[ℂ] Y).mkContinuous
    1 (fun a => (NonUnitalStarAlgHom.norm_apply_le (ι) a).trans_eq (one_mul _).symm)
      |>.comp (E).linkingCreationCompactCLM

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [α.PreservesStar] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem left_mul_includedCreation (a : A) (x : (E).hilbert.V) :
    (π) a * c.includedCreation x = c.includedCreation (c.representation a x) := by
  let T := c.toKasparovCycle.leftAdjointableCoefficient a
  let hT := c.toKasparovCycle.leftAdjointableCoefficient_continuous a
  change (E).firstLinkingMultiplier T hT * (ι) ((E).linkingCreationCompact x) =
    (ι) ((E).linkingCreationCompact (T.val x))
  rw [← (E).compactLinkingLeftCLM_inclusion, (E).compactLinkingLeftCLM_creation T hT]

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] [α.PreservesStar] [α.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem haarLinkingInclusion_ae (x : Lp (E).hilbert.V 1 μ) :
    (E).haarLinkingInclusion μ ((E).haarLinkingCoefficients μ x) =ᵐ[μ]
      fun g => c.includedCreation (x g) := by
  exact (HaarCrossedProduct.coe_mapCoefficients (ι).toNonUnitalAlgHom (continuous_nonUnitalCStarHom (ι))
    (D).compactEndomorphismsInclusion_equivariant ((E).haarLinkingCoefficients μ x)).trans
    (((E).haarLinkingCoefficients_ae μ x).fun_comp (ι))

private theorem linkingLeftConvolution (f : HaarCrossedProduct α μ) (x : Lp (E).hilbert.V 1 μ) :
    c.linkingLeftHaarMap μ f * (E).haarLinkingInclusion μ ((E).haarLinkingCoefficients μ x) =
      (E).haarLinkingInclusion μ ((E).haarLinkingCoefficients μ (c.haarL1Left μ f x)) := by
  let F := c.linkingLeftHaarMap μ f
  let X := (E).haarLinkingInclusion μ ((E).haarLinkingCoefficients μ x)
  have hf : (F : G → Y) =ᵐ[μ] (π) ∘ (⇑f) :=
    HaarCrossedProduct.coe_mapCoefficients (π).toNonUnitalAlgHom (continuous_nonUnitalCStarHom (π))
      c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant f
  have hx : (X : G → Y) =ᵐ[μ] c.includedCreation ∘ (⇑x) := c.haarLinkingInclusion_ae μ x
  have hz := (c.haarLinkingInclusion_ae μ (c.haarL1Left μ f x)).trans
    ((c.haarL1Left_ae μ f x).fun_comp c.includedCreation)
  apply HaarCrossedProduct.ext
  refine (HaarCrossedProduct.coe_mul F X).trans ((twistedConvolution_congr λ₁ μ hf hx).trans ?_)
  refine EventuallyEq.trans ?_ hz.symm
  filter_upwards [(c.integrable_haarLeftKernel μ f.integrable (L1.integrable_coeFn x)).prod_left_ae] with h hh
  change (∫ g, (π) (f g) * (λ₁) g (c.includedCreation (x (g⁻¹*h))) ∂μ) =
    c.includedCreation (∫ g, c.haarLeftKernel f x (g,h) ∂μ)
  refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans (c.includedCreation.integral_comp_comm hh)
  change (π) (f g) * (λ₁) g ((ι) ((E).linkingCreationCompact (x (g⁻¹*h)))) =
    c.includedCreation (c.representation (f g) ((E).act g (x (g⁻¹*h))))
  rw [← (D).compactEndomorphismsInclusion_equivariant, (E).linkingCreationCompact_equivariant]
  exact c.left_mul_includedCreation (f g) ((E).act g (x (g⁻¹*h)))

theorem haarRegularLeft_integratedValue (f : HaarCrossedProduct α μ) (x : Lp (E).hilbert.V 1 μ) :
    (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f) * ((E).haarCompactLinkingRectangularVector μ x).val =
      ((E).haarCompactLinkingRectangularVector μ (c.haarL1Left μ f x)).val := by
  have h (y : Lp (E).hilbert.V 1 μ) :
      ((E).haarCompactLinkingRectangularVector μ y).val =
        (P).integratedHaarAlgHom μ ((E).haarLinkingInclusion μ ((E).haarLinkingCoefficients μ y)) :=
    ((E).haarCompactLinkingRectangularVector_val μ y).trans
      (regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ)
        ((E).haarLinkingCoefficients μ y))
  rw [h x, h (c.haarL1Left μ f x), ← map_mul, c.linkingLeftConvolution μ f x]

end Bost.Analytic.ContinuousKasparovCycle

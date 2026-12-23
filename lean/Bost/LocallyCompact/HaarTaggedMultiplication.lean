module

public import Bost.LocallyCompact.HaarUnitizedWords
public import Bost.LocallyCompact.HaarWordDensity

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter WithLp Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G}
  [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

namespace HaarCrossedProduct

@[simp] theorem tagged_product_scalar (a b : B) :
    scalarQuotient 𝕜 (a*b) = scalarQuotient 𝕜 a * scalarQuotient 𝕜 b := map_mul _ _ _

theorem tagged_product_setIntegral (a b : B) {E : Set (HaarLabel G)} (hE : MeasurableSet E) :
    (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp (a*b)).snd g ∂μ) =
      scalarQuotient 𝕜 a • (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp b).snd g ∂μ) +
      scalarQuotient 𝕜 b • (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp a).snd g ∂μ) +
      ∫ u, indicator ((fun u : G × G => HaarLabel.mul (HaarLabel.ofGroup u.1)
        (HaarLabel.ofGroup u.2)) ⁻¹' E) (productKernel α (ofLp a).snd (ofLp b).snd) u ∂(μ.prod μ) := by
  let V := HaarLabel.ofGroup ⁻¹' E
  have hV : MeasurableSet (V : Set G) := HaarLabel.measurableEmbedding_ofGroup.measurable hE
  let f := (ofLp a).snd
  let k := (ofLp b).snd
  let c := scalarQuotient 𝕜 a
  let d := scalarQuotient 𝕜 b
  change (∫ g in V, (c • k+d • f+f*k : HaarCrossedProduct α μ) g ∂μ) = _
  have hmem : (fun u : G × G => u.1*u.2) ⁻¹' V =
      (fun u : G × G => HaarLabel.mul (HaarLabel.ofGroup u.1) (HaarLabel.ofGroup u.2)) ⁻¹' E := rfl
  rw [← hmem, ← setIntegral_twistedConvolution_endpoint μ α f.integrable k.integrable hV]
  have hc : Integrable (fun g => c • k g) μ := k.integrable.smul c
  have hd : Integrable (fun g => d • f g) μ := f.integrable.smul d
  have hf : Integrable (twistedConvolution α μ f k) μ := integrable_twistedConvolution α μ f.integrable k.integrable
  have he : (fun g => (c • k+d • f+f*k : HaarCrossedProduct α μ) g) =ᵐ[μ]
      fun g => c • k g+d • f g+twistedConvolution α μ f k g := by
    filter_upwards [coe_add (c • k+d • f) (f*k), coe_add (c • k) (d • f),
      coe_smul c k, coe_smul d f, coe_mul f k] with g hg hg' hc hd hf
    simpa only [Pi.add_apply, Pi.smul_apply, hg', hc,hd,hf] using hg
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  have h₁ := integral_add (μ := μ.restrict V) (hc.add hd).integrableOn hf.integrableOn
  have h₂ := integral_add (μ := μ.restrict V) hc.integrableOn hd.integrableOn
  simp only [Pi.add_apply] at h₁
  rw [h₁]
  change (∫ g in V, (fun g => c • k g) g+(fun g => d • f g) g ∂μ) +
    (∫ g in V, twistedConvolution α μ f k g ∂μ) = _
  rw [h₂, integral_smul, integral_smul]

theorem tagged_idempotent_merge (p : B) (hp : p*p = p)
    {E : Set (HaarLabel G)} (hE : MeasurableSet E) :
    (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp p).snd g ∂μ) =
      scalarQuotient 𝕜 p • (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp p).snd g ∂μ) +
      scalarQuotient 𝕜 p • (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp p).snd g ∂μ) +
      ∫ u, indicator ((fun u : G × G => HaarLabel.mul (HaarLabel.ofGroup u.1)
        (HaarLabel.ofGroup u.2)) ⁻¹' E) (productKernel α (ofLp p).snd (ofLp p).snd) u ∂(μ.prod μ) := by
  simpa only [hp] using tagged_product_setIntegral p p hE

end HaarCrossedProduct

end Bost.LocallyCompact

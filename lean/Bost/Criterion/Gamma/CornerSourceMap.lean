module

public import Bost.Criterion.Gamma.CornerSource
public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.Criterion.Gamma.CornerRegular

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "K₀" => cornerHilbert μ D

theorem source_comparison (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D)) (m : EquivHom D K)
    (hsecond : ∀ (d : D.alg.carrier) (z : essentialHilbert D),
      σ' (m.toHom d) (cornerSecond μ D z) = cornerSecond μ D (essentialCoefficient D d z))
    (hfirst : ∀ (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ),
      σ' (m.toHom d) (cornerFirst μ D y) = 0)
    (r : reducedCarrier μ D) :
    (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
        (faithfulCoefficientRepresentation_injective K.alg.carrier)
        (universalReducedHaarMap μ m.toHom m.equivariant r)).val =
      (sourceIsometry μ D).comp
        ((cornerRegular μ D r).comp (sourceCoisometry μ D)) := by
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (p := fun r => (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
        (faithfulCoefficientRepresentation_injective K.alg.carrier)
        (universalReducedHaarMap μ m.toHom m.equivariant r)).val =
      (sourceIsometry μ D).comp
        ((cornerRegular μ D r).comp (sourceCoisometry μ D)))
    (isClosed_eq ?_ ?_) (fun b => ?_) r
  · exact continuous_subtype_val.comp ((continuous_haarReducedRegularComparison K.alg.action μ
      (faithfulCoefficientRepresentation K.alg.carrier) σ'
      (faithfulCoefficientRepresentation_injective K.alg.carrier)).comp
        (continuous_universalReducedHaarMap μ m.toHom m.equivariant))
  · exact continuous_const.clm_comp ((continuous_cornerRegular μ D).clm_comp continuous_const)
  let b' : Lp D.alg.carrier 1 μ := b
  let mb := HaarCrossedProduct.mapCoefficients (μ := μ) (α := D.alg.action) (β := K.alg.action)
    m.toHom.toNonUnitalAlgHom (continuous_nonUnitalCStarHom m.toHom) m.equivariant b
  have h₁ : (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
        (faithfulCoefficientRepresentation_injective K.alg.carrier)
        (universalReducedHaarMap μ m.toHom m.equivariant
          (universalRegularHaarComparison D.alg.action μ b))).val =
      (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ')).integratedHaar μ (show Lp K.alg.carrier 1 μ from mb) := by
    rw [universalReducedHaarMap_apply]
    exact congrArg Subtype.val (haarReducedRegularComparison_apply K.alg.action μ
      (faithfulCoefficientRepresentation K.alg.carrier) σ'
      (faithfulCoefficientRepresentation_injective K.alg.carrier) mb)
  rw [h₁, cornerRegular_comparison]
  refine ContinuousLinearMap.ext fun F => ?_
  change (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ')).integratedHaar μ (show Lp K.alg.carrier 1 μ from mb) F =
    sourceIsometry μ D ((haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integratedHaar μ b' (sourceCoisometry μ D F))
  rw [CovariantRepresentation.integratedHaar_apply, CovariantRepresentation.integratedHaar_apply,
    ← (sourceIsometry μ D).integral_comp_comm
      ((haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integrable_homogeneous_apply μ (L1.integrable_coeFn b') _)]
  refine integral_congr_ae ?_
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := D.alg.action)
      (β := K.alg.action) m.toHom.toNonUnitalAlgHom (continuous_nonUnitalCStarHom m.toHom)
      m.equivariant b] with g hg
  change (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ')).homogeneous g (mb g) F = _
  rw [show mb g = m.toHom (b' g) from hg, source_homogeneous μ D K σ' m hsecond hfirst]

end Bost.Criterion.Gamma

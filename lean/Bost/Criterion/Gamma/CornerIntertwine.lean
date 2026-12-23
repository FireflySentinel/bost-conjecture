module

public import Bost.Criterion.Gamma.CornerColumn
public import Bost.Criterion.Gamma.CornerContinuity
public import Bost.Criterion.Gamma.CornerComplete
public import Bost.Criterion.Gamma.CornerRegular

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped TensorProduct

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem cornerLeft_source (b : HaarCrossedProduct D.alg.action μ)
    (a : Lp D.alg.carrier 2 μ ⊗[ℂ] essentialHilbert D) :
    cornerLeft μ D (universalRegularHaarComparison D.alg.action μ b)
        (cornerFirst μ D (firstSource μ D a)) =
      cornerFirst μ D (cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b)
        (firstSource μ D a)) := by
  have h : ((cornerLeft μ D (universalRegularHaarComparison D.alg.action μ b)).toLinearMap ∘ₗ
        (cornerFirst μ D).toLinearMap ∘ₗ firstSource μ D) =
      ((cornerFirst μ D).toLinearMap ∘ₗ
        (cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b)).toLinearMap ∘ₗ
        firstSource μ D) :=
    TensorProduct.ext' fun ζ η => cornerLeft_column μ D b ζ η
  exact LinearMap.congr_fun h a

theorem cornerLeft_comparison (b : HaarCrossedProduct D.alg.action μ)
    (y : Lp (essentialHilbert D) 2 μ) :
    cornerLeft μ D (universalRegularHaarComparison D.alg.action μ b) (cornerFirst μ D y) =
      cornerFirst μ D (cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b) y) := by
  have h := (denseRange_firstSource μ D).equalizer
    ((cornerLeft μ D (universalRegularHaarComparison D.alg.action μ b)).continuous.comp
      (cornerFirst μ D).continuous)
    ((cornerFirst μ D).continuous.comp
      (cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b)).continuous)
    (funext (cornerLeft_source μ D b))
  exact congrFun h y

theorem cornerLeft_first (r : reducedCarrier μ D) (y : Lp (essentialHilbert D) 2 μ) :
    cornerLeft μ D r (cornerFirst μ D y) = cornerFirst μ D (cornerRegular μ D r y) := by
  have h₁ : Continuous fun r => cornerLeft μ D r (cornerFirst μ D y) :=
    (continuous_cornerLeft μ D).clm_apply continuous_const
  have h₂ : Continuous fun r => cornerFirst μ D (cornerRegular μ D r y) :=
    (cornerFirst μ D).continuous.comp ((continuous_cornerRegular μ D).clm_apply continuous_const)
  have h := (denseRange_universalRegularHaarComparison D.alg.action μ).equalizer h₁ h₂
    (funext fun b => cornerLeft_comparison μ D b y)
  exact congrFun h r

end Bost.Criterion.Gamma

module

public import Bost.Criterion.Haar.ReducedFunctorBase
public import Bost.KK.ScalarIndex.Object
public import Mathlib.Analysis.CStarAlgebra.Multiplier

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty ENNReal MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

structure CentralAction (D : Obj.{u} ℂ G) (Y : Type w) [TopologicalSpace Y] [MulAction G Y] where
  hom : C₀(Y,ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, D.alg.carrier)
  central (f : C₀(Y,ℂ)) (d : D.alg.carrier) : (hom f).fst d = (hom f).snd d
  equivariant (g : G) (f f' : C₀(Y,ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y)) (d : D.alg.carrier) :
    (hom f').fst (D.alg.action g d) = D.alg.action g ((hom f).fst d)
  nondegenerate : Dense (Submodule.span ℂ {x | ∃ f d, (hom f).fst d = x} : Set D.alg.carrier)

theorem separableSpace_reducedCarrier (D : Obj.{u} ℂ G) : SeparableSpace (reducedCarrier μ D) := by
  let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  let : Fact ((1:ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let : SeparableSpace (HaarCrossedProduct D.alg.action μ) :=
    inferInstanceAs (SeparableSpace (Lp D.alg.carrier 1 μ))
  have hc : Continuous (universalRegularHaarComparison D.alg.action μ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun b =>
      (norm_universalRegularHaarComparison_le D.alg.action μ b).trans_eq (one_mul _).symm
  exact (denseRange_universalRegularHaarComparison D.alg.action μ).separableSpace hc

def reducedTrivialObj (H : Type w) [Group H] [TopologicalSpace H] (D : Obj.{u} ℂ G) :
    Obj.{max u v} ℂ H := by
  letI : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  letI : NonUnitalCStarAlgebra (reducedCarrier μ D) := universalReducedHaarCStarAlgebra D.alg.action μ
  letI : SeparableSpace (reducedCarrier μ D) := separableSpace_reducedCarrier μ D
  letI : Fact (IsCStar ℂ (reducedCarrier μ D)) := ⟨isCStar_of_nonUnitalCStarAlgebra _⟩
  exact ScalarIndex.trivialCoeffObj (𝕜 := ℂ) (G := H) (reducedCarrier μ D)

end Bost.Criterion.Gamma

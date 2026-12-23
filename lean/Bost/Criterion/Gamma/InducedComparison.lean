module

public import Bost.Criterion.Haar.ReducedFunctorBase

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Criterion.Haar Lafforgue.Dirac

universe u v

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]

theorem reducedCrossed_comparison (D E : Obj.{max u v} ℂ G) (f : EquivHom D E)
    (a : HaarCrossedProduct D.alg.action μ) :
    reducedCrossed.{max u v, v} μ f (universalRegularHaarComparison D.alg.action μ a) =
      universalRegularHaarComparison E.alg.action μ (crossed μ f a) := by
  let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  exact universalReducedHaarMap_apply μ f.toHom f.equivariant a

theorem reducedCrossed_inducedComparison (H : Subgroup G) [IsClosed (H : Set G)] [CompactSpace H]
    (B : Obj.{max u v} ℂ H) (D : Obj.{max u v} ℂ G) (f : EquivHom D (B.ind.{u,v} H))
    (a : HaarCrossedProduct D.alg.action μ) :
    reducedCrossed.{max u v, v} μ f (universalRegularHaarComparison D.alg.action μ a) =
      universalRegularHaarComparison (inducedAction H B.alg.action) μ (crossed μ f a) :=
  reducedCrossed_comparison.{u,v} μ D (B.ind.{u,v} H) f a

end Bost.Simplicial

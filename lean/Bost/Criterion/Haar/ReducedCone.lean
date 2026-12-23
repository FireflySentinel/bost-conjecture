module

public import Bost.Criterion.Haar.ReducedCylinder
public import Bost.Criterion.Haar.ReducedFunctor
public import Bost.Criterion.Haar.ConeExact

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic KK MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

omit [NeZero (BottData.c ℂ)] in
theorem reduced_cone_exact (j : ℤ) {A B : Obj.{u} ℂ G} (f : EquivHom A B) :
    Exact (image (reducedFunctor μ j) (proj f)) (image (reducedFunctor μ j) f) := by
  let i := reducedAlgebraMap μ (includeCone f)
  let q := reducedAlgebraMap μ (quotient f)
  have e := exact_algebra (𝕜 := ℂ) i q
  have hc := exact_of_cylinder f (reducedFunctor μ j) (reducedHomotopyInvariant μ j)
  have hi := (reducedCylinderInclusion_isometry μ f).isEmbedding
  have hz := reducedCylinder_zero μ f
  have hk := reducedCylinder_kernel μ f
  let s := reducedCylinderSection μ f
  have hs := reducedCylinderSection_apply μ f
  exact hc (e hi hz hk s hs j)

end Bost.Criterion.Haar

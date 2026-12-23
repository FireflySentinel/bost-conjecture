module

public import Bost.Criterion.Haar.RealReducedCylinder
public import Bost.Criterion.Haar.RealReducedHomotopy
public import Bost.Criterion.Haar.ConeExact

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic KK MeyerNest.KKCone

universe u v

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]

omit [NeZero (BottData.c ℝ)] in
theorem real_reduced_cone_exact (j : ℤ) {A B : Obj.{u} ℝ G} (f : EquivHom A B) :
    Exact (image (regularReducedFunctor μ j) (proj f)) (image (regularReducedFunctor μ j) f) := by
  let i := regularReducedAlgebraMap μ (includeCone f)
  let q := regularReducedAlgebraMap μ (quotient f)
  have e := exact_algebra (𝕜 := ℝ) i q
  have hc := exact_of_cylinder f (regularReducedFunctor μ j) (regularReducedHomotopyInvariant μ j)
  have hi := (realReducedCylinderInclusion_isometry μ f).isEmbedding
  have hz := realReducedCylinder_zero μ f
  have hk := realReducedCylinder_kernel μ f
  let s := realReducedCylinderSection μ f
  have hs := realReducedCylinderSection_apply μ f
  have h := e hi hz hk s hs j
  dsimp only [image, regularReducedFunctor, regularReducedCrossedFunctor,
    BanachAlgebraObject.kFunctor, regularReducedAlgebra, regularReducedAlgebraMap,
    Functor.comp_map, Functor.comp_obj, i, q] at hc h ⊢
  exact hc h

end Bost.Criterion.Haar

module

public import Bost.Criterion.Haar.GroupCoproduct
public import Bost.Criterion.Haar.ComplexRegularCoproductFinite
public import Bost.Analytic.KSubalgebraCoproduct
public import Bost.KK.Coproduct.Universal

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical DirectSum

namespace Bost.Criterion.Haar

open KK Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {ι : Type} [Countable ι] (j : ℤ) (X : ι → Obj.{u} ℂ G)

set_option backward.isDefEq.respectTransparency false

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem complexRegularReducedSumInclusion_bijective :
    Function.Bijective (DirectSum.toAddMonoid (fun i =>
      (image (regularReducedFunctor μ j) (KK.Coproduct.ιHom X i)).hom)) := by
  let E := complexRegularReducedStage μ X
  let B (i : ι) := Reduced μ (X i).alg
  let normFactor : ∀ i, NonUnitalNormedRing (B i) := fun i => inferInstanceAs (NonUnitalNormedRing (Reduced μ (X i).alg))
  let moduleFactor : ∀ i, NormedSpace ℂ (B i) := fun i => inferInstanceAs (NormedSpace ℂ (Reduced μ (X i).alg))
  let towerFactor : ∀ i, IsScalarTower ℂ (B i) (B i) := fun i =>
    inferInstanceAs (IsScalarTower ℂ (Reduced μ (X i).alg) (Reduced μ (X i).alg))
  let commFactor : ∀ i, SMulCommClass ℂ (B i) (B i) := fun i =>
    inferInstanceAs (SMulCommClass ℂ (Reduced μ (X i).alg) (Reduced μ (X i).alg))
  let completeFactor : ∀ i, CompleteSpace (B i) := fun i => inferInstanceAs (CompleteSpace (Reduced μ (X i).alg))
  let p := complexRegularReducedEval μ X
  let q := complexRegularReducedInsert μ X
  have hdiag := complexRegularReducedEval_insert μ X
  have hoff {i k : ι} (hki : k ≠ i) := complexRegularReducedEval_insert_of_ne μ X hki
  let applyExhaustion := @NonUnitalKExhaustion.subalgebra_directSum_inclusion_bijective ℂ
    inferInstance inferInstance inferInstance inferInstance ι (Reduced μ (KK.Coproduct.obj X).alg)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    B normFactor moduleFactor towerFactor commFactor completeFactor
  have hm (s t : Finset ι) (h : s ⊆ t) := complexRegularReducedStage_mono μ X h
  have hc := isClosed_complexRegularReducedStage μ X
  have hd := dense_iUnion_complexRegularReducedStage μ X
  have hp := continuous_complexRegularReducedEval μ X
  have hq := continuous_complexRegularReducedInsert μ X
  have hz (s : Finset ι) (i : ι) (hi : i ∉ s) (x : E s) : p i x.val = 0 :=
    complexRegularReducedEval_stage_eq_zero μ X hi x
  let P := complexRegularReducedStageToProduct μ X
  have hP := complexRegularReducedStageToProduct_isEmbedding μ X
  have hs (s : Finset ι) := (complexRegularReducedStageToProduct_rightInverse μ X s).surjective
  have he (s : Finset ι) (i : ↥s) (x : E s) : P s x i = p i.val x.val := rfl
  exact applyExhaustion E hm hc hd p hp q hq hdiag hoff hz P hP hs he j

end Bost.Criterion.Haar

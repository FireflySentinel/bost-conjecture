module

public import Bost.Criterion.Haar.GroupCoproduct
public import Bost.Criterion.Haar.RealReducedCoproductFinite
public import Bost.Criterion.Haar.RealReducedLiftCore
public import Bost.Analytic.KSubalgebraCoproduct
public import Bost.KK.Coproduct.Universal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical DirectSum

namespace Bost.Criterion.Haar

open KK Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {ι : Type} [Countable ι] (j : ℤ) (X : ι → Obj.{u} ℝ G)

local instance realReducedCoproductD : NeZero (BottData.d ℝ) := ⟨by decide⟩
local instance realReducedCoproductC : NeZero (BottData.c ℝ) := ⟨by decide⟩

section Exhaustion

universe w

variable {κ : Type} {A : BanachAlgebraObject.{w} ℝ} {B : κ → BanachAlgebraObject.{w} ℝ}

private theorem kFunctor_directSum_bijective (n : ℤ)
    (E : Finset κ → NonUnitalSubalgebra ℝ A.A)
    (hm : Monotone E) (hc : ∀ s, IsClosed (E s : Set A.A)) (hd : Dense (⋃ s, (E s : Set A.A)))
    (p : ∀ i, A ⟶ B i) (q : ∀ i, B i ⟶ A) (hdiag : ∀ i x, (p i).hom ((q i).hom x) = x)
    (hoff : ∀ {i k}, k ≠ i → ∀ x, (p k).hom ((q i).hom x) = 0)
    (hz : ∀ s i, i ∉ s → ∀ x : E s, (p i).hom x.val = 0)
    (P : ∀ s : Finset κ, E s →ₙₐ[ℝ] (∀ i : ↥s, (B i.val).A))
    (hP : ∀ s, Topology.IsEmbedding (P s)) (hs : ∀ s, Function.Surjective (P s))
    (he : ∀ (s : Finset κ) (i : ↥s) (x : E s), P s x i = (p i.val).hom x.val) :
    Function.Bijective (DirectSum.toAddMonoid (fun i =>
      ((BanachAlgebraObject.kFunctor n).map (q i)).hom)) :=
  NonUnitalKExhaustion.subalgebra_directSum_inclusion_bijective E hm hc hd
    (fun i => (p i).hom) (fun i => (p i).continuous) (fun i => (q i).hom)
    (fun i => (q i).continuous) hdiag hoff hz P hP hs he n

end Exhaustion

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

theorem realReducedSumInclusion_bijective :
    Function.Bijective (DirectSum.toAddMonoid (fun i =>
      (image (regularReducedFunctor μ j) (KK.Coproduct.ιHom X i)).hom)) := by
  have h := kFunctor_directSum_bijective (A := regularReducedAlgebra μ (KK.Coproduct.obj X))
    (B := fun i => regularReducedAlgebra μ (X i)) j (realReducedStage μ X)
    (fun _ _ h => realReducedStage_mono μ X h) (isClosed_realReducedStage μ X)
    (dense_iUnion_realReducedStage μ X)
    (fun i => regularReducedAlgebraMap μ (KK.Coproduct.πHom X i))
    (fun i => regularReducedAlgebraMap μ (KK.Coproduct.ιHom X i))
    (realReducedEval_insert μ X) (fun hki => realReducedEval_insert_of_ne μ X hki)
    (fun _ _ hi x => realReducedEval_stage_eq_zero μ X hi x) (realReducedStageToProduct μ X)
    (realReducedStageToProduct_isEmbedding μ X)
    (fun s => (realReducedStageToProduct_rightInverse μ X s).surjective)
    (fun _ _ _ => rfl)
  exact h

theorem realReducedLift_preserves :
    PreservesColimit (Discrete.functor X) (realReducedLift μ j) := by
  apply preservesColimit_of_preserves_colimit_cocone (KK.Coproduct.isColimit X)
  apply (isColimitMapCoconeCofanMkEquiv (realReducedLift μ j) X
    (fun i => ofHom (KK.Coproduct.ιHom X i))).symm.toFun
  apply isColimit_additive
  simp_rw [realReducedLift_hom]
  have h := realReducedSumInclusion_bijective μ j X
  exact h

end Bost.Criterion.Haar

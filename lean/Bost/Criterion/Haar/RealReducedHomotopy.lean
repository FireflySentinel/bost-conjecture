module

public import Bost.Criterion.Haar.RealReducedFunctorBase
public import Bost.Criterion.Haar.Homotopy

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped unitInterval

namespace Bost.Criterion.Haar

open KK Statement LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y : Obj.{u} 𝕜 G}

set_option backward.isDefEq.respectTransparency false

theorem continuous_regularReducedFamily (H : I → X.alg.carrier →⋆ₙₐ[𝕜] Y.alg.carrier)
    (hH : Continuous fun z : I × X.alg.carrier => H z.1 z.2)
    (he : ∀ t g x, H t (X.alg.action g x) = Y.alg.action g (H t x)) :
    Continuous (fun z : I × Reduced μ X.alg =>
      regularReducedCrossed μ (⟨H z.1, he z.1⟩ : EquivHom X Y) z.2) := by
  let f (t : I) : EquivHom X Y := ⟨H t, he t⟩
  let F : I × Reduced μ X.alg → Reduced μ Y.alg := fun z =>
    regularReducedCrossed μ (f z.1) z.2
  apply continuous_prod_of_dense_continuous_lipschitzWith' F 1 (denseRange_toReduced μ X.alg)
  · intro t
    exact AddMonoidHomClass.lipschitz_of_bound_nnnorm (regularReducedCrossed μ (f t)) 1
      (fun x => (Statement.norm_reducedMap_le μ (H t) (f t).norm_le (he t) x).trans_eq (one_mul _).symm)
  · rintro _ ⟨a, rfl⟩
    have h := HaarCrossedProduct.continuous_familyAt_apply (μ := μ)
      (α := X.alg.action) (β := Y.alg.action) (fun t => (H t).toNonUnitalAlgHom)
      hH (fun t => (f t).norm_le) he a
    have hc := (continuous_toReduced μ Y.alg).comp h
    exact hc.congr (fun t => (regularReducedCrossed_apply μ (f t) a).symm)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

theorem regularReducedHomotopyInvariant (j : ℤ) :
    HomotopyInvariant (regularReducedFunctor.{u,v} (𝕜 := 𝕜) μ j) := by
  intro X Y H hH he
  let p (t : I) : EquivHom (X : Obj.{u} 𝕜 G) Y := ⟨H t, he t⟩
  have h := path_eq (X := regularReducedAlgebra μ X) (Y := regularReducedAlgebra μ Y) j
    (fun t => regularReducedAlgebraMap μ (p t)) (continuous_regularReducedFamily μ H hH he)
  exact h

end Bost.Criterion.Haar

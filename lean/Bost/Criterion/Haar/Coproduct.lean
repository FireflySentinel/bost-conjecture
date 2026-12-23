module

public import Bost.Criterion.Haar.GroupCoproduct
public import Bost.Criterion.Haar.Lift
public import Bost.KK.Coproduct.Universal
public import Bost.LocallyCompact.HaarC0KDirectSum

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

attribute [local instance] Bost.LocallyCompact.coefficientSumReal
  Bost.LocallyCompact.coefficientSumRealTower Bost.LocallyCompact.coefficientSumRealMulTower
  Bost.LocallyCompact.coefficientSumRealMulComm

open KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {ι : Type} [Countable ι] (j : ℤ) (X : ι → Obj.{u} 𝕜 G)


variable [NeZero (BottData.c 𝕜)]

private theorem bijective_from_inverse {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (q : B →+ A) (h : p.comp q = AddMonoidHom.id _) (hp : Function.Injective p) :
    Function.Bijective q := by
  have hi : Function.LeftInverse p q := fun t => DFunLike.congr_fun h t
  exact ⟨hi.injective,fun x => ⟨_,hp (hi (p x))⟩⟩

omit [Countable ι] in
theorem sum_bijective :
    Function.Bijective (haarC0KSumInclusion (fun i => (X i).alg.action) μ j) := by
  let α := fun i => (X i).alg.action
  have hh := bijective_from_inverse (haarC0KCoordinates α μ j) (haarC0KSumInclusion α μ j)
    (haarC0KCoordinates_comp_sumInclusion α μ j) (haarC0KCoordinates_injective α μ j)
  exact hh

variable [LocallyCompactSpace G] [T2Space G]

omit [Countable ι] [NeZero (BottData.c 𝕜)] in
private theorem bijective_sum_transport.{w} {M : ι → Type w} {H Z : Type w}
    [∀ i, NonUnitalNormedRing (M i)] [∀ i, NormedSpace 𝕜 (M i)]
    [∀ i, IsScalarTower 𝕜 (M i) (M i)] [∀ i, SMulCommClass 𝕜 (M i) (M i)]
    [NonUnitalNormedRing H] [NormedSpace 𝕜 H] [IsScalarTower 𝕜 H H] [SMulCommClass 𝕜 H H]
    [NonUnitalNormedRing Z] [NormedSpace 𝕜 Z] [IsScalarTower 𝕜 Z Z] [SMulCommClass 𝕜 Z Z]
    (f : ∀ i, M i →ₙₐ[𝕜] H) (g : ∀ i, M i →ₙₐ[𝕜] Z) (e : H →ₙₐ[𝕜] Z)
    (h : ∀ i, g i = e.comp (f i)) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (he : Continuous e) (hb : Function.Bijective (nonUnitalKComparisonMap e he j))
    (hs : Function.Bijective (DirectSum.toAddMonoid
      fun i => nonUnitalKComparisonMap (f i) (hf i) j)) :
    Function.Bijective (DirectSum.toAddMonoid
      fun i => nonUnitalKComparisonMap (g i) (hg i) j) := by
  have hk : (DirectSum.toAddMonoid fun i => nonUnitalKComparisonMap (g i) (hg i) j) =
      (nonUnitalKComparisonMap e he j).comp
        (DirectSum.toAddMonoid fun i => nonUnitalKComparisonMap (f i) (hf i) j) := by
    refine DirectSum.addHom_ext fun i x => ?_
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
      nonUnitalKComparisonMap_congr j (h i) (hg i) (he.comp (hf i)),
      nonUnitalKComparisonMap_comp j (f i) e (hf i) he (he.comp (hf i)), AddMonoidHom.comp_apply]
  rw [hk, AddMonoidHom.coe_comp]
  exact hb.comp hs

theorem lift_preserves :
    PreservesColimit (Discrete.functor X) (lift μ j) := by
  apply preservesColimit_of_preserves_colimit_cocone (KK.Coproduct.isColimit X)
  apply (isColimitMapCoconeCofanMkEquiv (lift μ j) X
    (fun i => ofHom (KK.Coproduct.ιHom X i))).symm.toFun
  apply isColimit_additive
  simp_rw [lift_hom]
  have hh := sum_bijective μ j X
  have he (i : ι) : crossed μ (KK.Coproduct.ιHom X i) =
      haarC0Insert (fun i => (X i).alg.action) μ i := NonUnitalAlgHom.ext fun _ => rfl
  let e : HaarCrossedProduct (c0CoefficientAction (fun i => (X i).alg.action)) μ →ₙₐ[𝕜]
      GAlgebra.Crossed μ (KK.Coproduct.obj X).alg := NonUnitalAlgHom.id 𝕜 _
  have hec : Continuous e := continuous_id
  have hb : Function.Bijective (nonUnitalKComparisonMap e hec j) :=
    nonUnitalKComparisonMap_bijective e Topology.IsEmbedding.id (fun y => ⟨y, rfl⟩) hec j
  have h₁ := hh
  unfold haarC0KSumInclusion haarC0KInclude at h₁
  have h₂ := bijective_sum_transport j
    (fun i => haarC0Insert (fun i => (X i).alg.action) μ i)
    (fun i => crossed μ (KK.Coproduct.ιHom X i)) e
    (fun i => (he i).trans (NonUnitalAlgHom.ext fun _ => rfl))
    (fun i => continuous_haarC0Insert (fun i => (X i).alg.action) μ i)
    (fun i => continuous_crossed μ (KK.Coproduct.ιHom X i)) hec hb h₁
  dsimp only [image, functor, crossedFunctor, BanachAlgebraObject.kFunctor,
    Functor.comp_map, Functor.comp_obj, algebra, algebraMap, AddCommGrpCat.hom_ofHom]
  exact h₂

end Bost.Criterion.Haar

module

public import Bost.Criterion.Haar.ComplexRegularCoproductK
public import Bost.Criterion.Haar.ComplexRegularModelMaps
public import Bost.Criterion.Haar.GroupCoproduct
public import Bost.Criterion.Haar.ReducedLift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped DirectSum Classical

namespace Bost.Criterion.Haar

open Analytic KK

universe u v

private theorem sum_bijective_transfer {ι : Type} {A B : ι → Type*} {C D : Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [AddCommGroup C] [AddCommGroup D]
    (f : ∀ i, A i →+ C) (g : ∀ i, B i →+ D) (a : ∀ i, A i →+ B i) (b : C →+ D)
    (ha : ∀ i, Function.Bijective (a i)) (hb : Function.Bijective b)
    (hcomm : ∀ i, b.comp (f i) = (g i).comp (a i))
    (hg : Function.Bijective (DirectSum.toAddMonoid g)) :
    Function.Bijective (DirectSum.toAddMonoid f) := by
  let e (i : ι) := AddEquiv.ofBijective (a i) (ha i)
  let p := DirectSum.toAddMonoid (fun i => (DirectSum.of B i).comp ((e i).toAddMonoidHom))
  let q := DirectSum.toAddMonoid (fun i => (DirectSum.of A i).comp ((e i).symm.toAddMonoidHom))
  have hpq : p.comp q = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i x
    change p (q (DirectSum.of B i x)) = DirectSum.of B i x
    simp only [p,q,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply]
    exact congrArg (DirectSum.of B i) ((e i).apply_symm_apply x)
  have hqp : q.comp p = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i x
    change q (p (DirectSum.of A i x)) = DirectSum.of A i x
    simp only [p,q,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply]
    exact congrArg (DirectSum.of A i) ((e i).symm_apply_apply x)
  have hp : Function.Bijective p :=
    ⟨(show Function.LeftInverse q p from DFunLike.congr_fun hqp).injective,
      (show Function.RightInverse q p from DFunLike.congr_fun hpq).surjective⟩
  have hc : b.comp (DirectSum.toAddMonoid f) = (DirectSum.toAddMonoid g).comp p := by
    apply DirectSum.addHom_ext
    intro i x
    change b (DirectSum.toAddMonoid f (DirectSum.of A i x)) =
      DirectSum.toAddMonoid g (p (DirectSum.of A i x))
    simp only [p,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply]
    exact DFunLike.congr_fun (hcomm i) x
  have he : ∀ x, b (DirectSum.toAddMonoid f x) = DirectSum.toAddMonoid g (p x) :=
    DFunLike.congr_fun hc
  refine ⟨fun x y h => hp.1 (hg.1 ((he x).symm.trans ((congrArg b h).trans (he y)))),fun y => ?_⟩
  obtain ⟨z,hz⟩ := hg.2 (b y)
  obtain ⟨x,hx⟩ := hp.2 z
  exact ⟨x,hb.1 ((he x).trans ((congrArg (DirectSum.toAddMonoid g) hx).trans hz))⟩

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  {ι : Type} [Countable ι] (j : ℤ) (X : ι → Obj.{u} ℂ G)

theorem reducedSumInclusion_bijective :
    Function.Bijective (DirectSum.toAddMonoid (fun i =>
      (image (reducedFunctor μ j) (KK.Coproduct.ιHom X i)).hom)) := by
  exact sum_bijective_transfer
    (fun i => (image (reducedFunctor μ j) (KK.Coproduct.ιHom X i)).hom)
    (fun i => (image (regularReducedFunctor μ j) (KK.Coproduct.ιHom X i)).hom)
    (fun i => packedReducedModelK μ (X i) j) (packedReducedModelK μ (KK.Coproduct.obj X) j)
    (fun i => packedReducedModelK_bijective μ (X i) j)
    (packedReducedModelK_bijective μ (KK.Coproduct.obj X) j)
    (fun i => packedReducedModelK_natural μ (KK.Coproduct.ιHom X i) j)
    (complexRegularReducedSumInclusion_bijective μ j X)

theorem reducedLift_preserves :
    PreservesColimit (Discrete.functor X) (reducedLift μ j) := by
  apply preservesColimit_of_preserves_colimit_cocone (KK.Coproduct.isColimit X)
  apply (isColimitMapCoconeCofanMkEquiv (reducedLift μ j) X
    (fun i => ofHom (KK.Coproduct.ιHom X i))).symm.toFun
  apply isColimit_additive
  simp_rw [reducedLift_hom]
  have h := reducedSumInclusion_bijective μ j X
  exact h

end Bost.Criterion.Haar

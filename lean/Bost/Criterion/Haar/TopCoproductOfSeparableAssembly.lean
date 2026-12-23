module

public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.Coproduct
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical DirectSum

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK

universe u v

private theorem directSum_bijective_of_isColimit {ι : Type} {A : ι → AddCommGrpCat.{v}} {B : AddCommGrpCat.{v}}
    (a : ∀ i, A i ⟶ B) (ha : IsColimit (Cofan.mk B a)) :
    Function.Bijective (DirectSum.toAddMonoid fun i => (a i).hom) := by
  let M := AddCommGrpCat.of (⨁ i, A i)
  let ιM (i : ι) : A i ⟶ M := AddCommGrpCat.ofHom (DirectSum.of (fun i => ↑(A i)) i)
  have he : DirectSum.toAddMonoid (fun i => (ιM i).hom) = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i x
    exact DirectSum.toAddMonoid_of _ _ _
  have hi : IsColimit (Cofan.mk M ιM) := isColimit_additive ιM (he.symm ▸ Function.bijective_id)
  let e := hi.coconePointUniqueUpToIso ha
  have hm : e.hom.hom = DirectSum.toAddMonoid (fun i => (a i).hom) := by
    apply DirectSum.addHom_ext
    intro i x
    rw [DirectSum.toAddMonoid_of]
    exact ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom hi ha ⟨i⟩) x
  rw [← hm]
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ]
  (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (h : ∀ A : Obj.{u} 𝕜 G, Function.Bijective ((family μ S).assemble A))
  {ι : Type} [Countable ι] (X : ι → Obj.{u} 𝕜 G)

attribute [local instance] Top.group

abbrev topCoproductInclusion : (⨁ i, Top.space S (X i)) →+ Top.space S (KK.Coproduct.obj X) :=
  DirectSum.toAddMonoid (fun i => Top.map S (ofHom (KK.Coproduct.ιHom X i)))

private def familyIso {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}} [F.Additive]
    (e : Top.Family S F) (he : ∀ A, Function.Bijective (e.assemble A)) :
    Top.functor S ≅ F ⋙ AddCommGrpCat.uliftFunctor.{u+1} := by
  let i := e.assembly
  letI (A : Obj.{u} 𝕜 G) : IsIso (i.app A) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (AddEquiv.ulift.symm.bijective.comp (he A))
  let : IsIso i := NatIso.isIso_of_isIso_app i
  exact asIso i

include h in
private def assemblyCoproductIso := familyIso S (family (𝕜 := 𝕜) μ S) h

include h in
theorem top_preserves_coproduct : PreservesColimit (Discrete.functor X) (Top.functor S) := by
  let : PreservesColimit (Discrete.functor X) (lift (𝕜 := 𝕜) μ 0) := lift_preserves μ 0 X
  exact preservesColimit_of_natIso _ (assemblyCoproductIso μ S h).symm

include h in
theorem topCoproduct_bijective : Function.Bijective (topCoproductInclusion S X) := by
  let := top_preserves_coproduct μ S h X
  have hc := isColimitOfPreserves (Top.functor S) (KK.Coproduct.isColimit X)
  have hc' := (isColimitMapCoconeCofanMkEquiv (Top.functor S) X
    (fun i => ofHom (KK.Coproduct.ιHom X i))).toFun hc
  exact directSum_bijective_of_isColimit _ hc'

include h in
theorem topCoproduct_surjective : Function.Surjective (topCoproductInclusion S X) :=
  (topCoproduct_bijective μ S h X).2

include h in
theorem topCoproduct_finite (x : Top.space S (KK.Coproduct.obj X)) :
    ∃ (s : Finset ι) (y : ∀ i, Top.space S (X i)),
      x = ∑ i ∈ s, Top.map S (ofHom (KK.Coproduct.ιHom X i)) (y i) := by
  obtain ⟨z,rfl⟩ := topCoproduct_surjective μ S h X x
  refine ⟨z.support,z,?_⟩
  calc
    topCoproductInclusion S X z = topCoproductInclusion S X (∑ i ∈ z.support, DirectSum.of _ i (z i)) :=
      congrArg (topCoproductInclusion S X) (DirectSum.sum_support_of z).symm
    _ = _ := by rw [_root_.map_sum]; apply Finset.sum_congr rfl; intro i _; exact DirectSum.toAddMonoid_of _ _ _


end Bost.Criterion.Haar

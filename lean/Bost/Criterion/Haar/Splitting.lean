module

public import Bost.Criterion.Haar.Functor
public import Bost.LocallyCompact.HaarSplitK

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

theorem split_group {X Y Z : AddCommGrpCat.{w}}
    (i : X ⟶ Y) (q : Y ⟶ Z) (s : Z ⟶ Y)
    (hi : Function.Injective i) (hz : ∀ x, q (i x) = 0) (hs : ∀ z, q (s z) = z)
    (hlift : ∀ y, q y = 0 → ∃ x, i x = y) :
    ∃ r : Y ⟶ X, i ≫ r = 𝟙 X ∧ s ≫ r = 0 ∧ i ≫ q = 0 ∧ r ≫ i + q ≫ s = 𝟙 Y := by
  choose R hR using fun y => hlift (y - s (q y)) (by rw [map_sub,hs,sub_self])
  let r : Y →+ X :=
    { toFun := R
      map_zero' := hi (by simp [hR])
      map_add' := fun x y => hi (by rw [hR,map_add,map_add,map_add,hR,hR]; abel) }
  refine ⟨AddCommGrpCat.ofHom r,?_,?_,?_,?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change R (i x) = x
    apply hi
    rw [hR,hz,map_zero,sub_zero]
  · apply ConcreteCategory.hom_ext
    intro z
    change R (s z) = 0
    apply hi
    rw [hR,hs,sub_self,map_zero]
  · exact ConcreteCategory.hom_ext _ _ hz
  · apply ConcreteCategory.hom_ext
    intro y
    change i (R y) + s (q y) = y
    rw [hR,sub_add_cancel]

open Topology

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {X Y Z : BanachAlgebraObject.{w} 𝕜}
  (i : X ⟶ Y) (q : Y ⟶ Z) (s : Z ⟶ Y)
  (hi : IsEmbedding i.hom) (hz : ∀ x, q.hom (i.hom x) = 0)
  (hs : ∀ z, q.hom (s.hom z) = z)
  (hlift : ∀ y, q.hom y = 0 → ∃ x, i.hom x = y)


include hi hz hs hlift in
theorem map_injective (j : ℤ) :
    Function.Injective ((BanachAlgebraObject.kFunctor j).map i) := by
  let e := relativeIdealKEquiv (scalarQuotient 𝕜 (I := X.A))
    (unitizedComparisonContinuous q.hom q.continuous)
    (unitizedComparisonContinuous i.hom hi.continuous) (scalarSection 𝕜 (I := Z.A))
    (split_unitization_square i.hom q.hom hi q.continuous hz) (unitizedComparison_isEmbedding i.hom hi)
    (split_unitization_liftZero i.hom q.hom hi q.continuous hlift)
    (unitizedComparisonContinuous s.hom s.continuous)
    (split_unitization_section q.hom s.hom q.continuous s.continuous hs)
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) j
  intro a b hab
  have h := congrArg (fun a : ↥(NonUnitalK 𝕜 (I := Y.A) j) => a.val) hab
  exact e.injective (Subtype.ext h)

omit [NeZero (BottData.c 𝕜)] in
theorem kFunctor_zero (j : ℤ) :
    (BanachAlgebraObject.kFunctor j).map (⟨0,continuous_const⟩ : X ⟶ Z) = 0 := by
  apply ConcreteCategory.hom_ext
  intro a
  exact DFunLike.congr_fun (nonUnitalKComparisonMap_zero (𝕜 := 𝕜) (A := X.A) (B := Z.A) j) a

include hi hz hs hlift in
theorem split_algebra (j : ℤ) :
    let F := BanachAlgebraObject.kFunctor (𝕜 := 𝕜) j
    ∃ r : F.obj Y ⟶ F.obj X, F.map i ≫ r = 𝟙 _ ∧ F.map s ≫ r = 0 ∧
      F.map i ≫ F.map q = 0 ∧ r ≫ F.map i + F.map q ≫ F.map s = 𝟙 _ := by
  let F := BanachAlgebraObject.kFunctor (𝕜 := 𝕜) j
  have h₀ : i ≫ q = ⟨0,continuous_const⟩ :=
    BanachAlgebraObject.Hom.ext (NonUnitalAlgHom.ext hz)
  have h₁ : s ≫ q = 𝟙 Z := BanachAlgebraObject.Hom.ext (NonUnitalAlgHom.ext hs)
  have h₂ : F.map i ≫ F.map q = 0 := by rw [← F.map_comp,h₀]; exact kFunctor_zero j
  have h₃ : F.map s ≫ F.map q = 𝟙 _ := by rw [← F.map_comp,h₁,F.map_id]
  refine split_group (F.map i) (F.map q) (F.map s) (map_injective i q s hi hz hs hlift j)
    (fun a => ConcreteCategory.congr_hom h₂ a) (fun z => ConcreteCategory.congr_hom h₃ z) ?_
  intro y hy
  exact exists_nonUnitalK_preimage_of_linearSplit i.hom q.hom hi q.continuous
    hz hlift s.hom s.continuous (map_zero s.hom) hs j hy

end Bost.Criterion.Haar

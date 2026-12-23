module

public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.HaarCoefficientComposition

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]


local instance lawSourceCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct α μ) :=
  universalReducedHaarCStarAlgebra α μ

local instance lawSourceSemiring : NonUnitalNonAssocSemiring ↥(UniversalReducedHaarCrossedProduct α μ) :=
  (lawSourceCStar (α := α) (μ := μ)).toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance lawSourceAction : DistribMulAction ℂ ↥(UniversalReducedHaarCrossedProduct α μ) :=
  (lawSourceCStar (α := α) (μ := μ)).toNormedSpace.toModule.toDistribMulAction

local instance lawIntermediateCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ

local instance lawIntermediateSemiring : NonUnitalNonAssocSemiring ↥(UniversalReducedHaarCrossedProduct β μ) :=
  (lawIntermediateCStar (β := β) (μ := μ)).toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance lawIntermediateAction : DistribMulAction ℂ ↥(UniversalReducedHaarCrossedProduct β μ) :=
  (lawIntermediateCStar (β := β) (μ := μ)).toNormedSpace.toModule.toDistribMulAction

local instance lawTargetCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct γ μ) :=
  universalReducedHaarCStarAlgebra γ μ

local instance lawTargetSemiring : NonUnitalNonAssocSemiring ↥(UniversalReducedHaarCrossedProduct γ μ) :=
  (lawTargetCStar (γ := γ) (μ := μ)).toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance lawTargetAction : DistribMulAction ℂ ↥(UniversalReducedHaarCrossedProduct γ μ) :=
  (lawTargetCStar (γ := γ) (μ := μ)).toNormedSpace.toModule.toDistribMulAction

theorem universalReducedHaarMap_id :
    universalReducedHaarMap μ (NonUnitalStarAlgHom.id ℂ A) (α := α) (β := α) (fun _ _ => rfl) =
      NonUnitalStarAlgHom.id ℂ ↥(UniversalReducedHaarCrossedProduct α μ) := by
  let φ := NonUnitalStarAlgHom.id ℂ A
  let hφ : ∀ g a, φ (α g a) = α g (φ a) := fun _ _ => rfl
  have h : (universalReducedHaarMap μ φ hφ : ↥(UniversalReducedHaarCrossedProduct α μ) → _) = id := by
    refine (denseRange_universalRegularHaarComparison α μ).equalizer
      (continuous_universalReducedHaarMap μ φ hφ) continuous_id ?_
    funext a
    change universalReducedHaarMap μ φ hφ (universalRegularHaarComparison α μ a) =
      universalRegularHaarComparison α μ a
    rw [universalReducedHaarMap_apply μ φ hφ]
    apply congrArg (universalRegularHaarComparison α μ)
    exact DFunLike.congr_fun (HaarCrossedProduct.mapCoefficients_id (α := α) (μ := μ)) a
  apply NonUnitalStarAlgHom.ext
  exact congrFun h

theorem universalReducedHaarMap_comp
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C)
    (hf : ∀ s a, f (α s a) = β s (f a)) (hg : ∀ s b, g (β s b) = γ s (g b)) :
    universalReducedHaarMap μ (g.comp f) (fun s a => (congrArg g (hf s a)).trans (hg s (f a))) =
      (universalReducedHaarMap μ g hg).comp (universalReducedHaarMap μ f hf) := by
  let hgf : ∀ s a, (g.comp f) (α s a) = γ s ((g.comp f) a) :=
    fun s a => (congrArg g (hf s a)).trans (hg s (f a))
  let fL := HaarCrossedProduct.mapCoefficients (μ := μ) f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) hf
  let gL := HaarCrossedProduct.mapCoefficients (μ := μ) g.toNonUnitalAlgHom (continuous_nonUnitalCStarHom g) hg
  let gfL := HaarCrossedProduct.mapCoefficients (μ := μ) (g.comp f).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (g.comp f)) hgf
  have hL (a : HaarCrossedProduct α μ) : gfL a = gL (fL a) :=
    DFunLike.congr_fun
      (HaarCrossedProduct.mapCoefficients_comp (μ := μ) f.toNonUnitalAlgHom g.toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom f) (continuous_nonUnitalCStarHom g) hf hg) a
  have hEq : (universalReducedHaarMap μ (g.comp f) hgf :
      ↥(UniversalReducedHaarCrossedProduct α μ) → ↥(UniversalReducedHaarCrossedProduct γ μ)) =
        (universalReducedHaarMap μ g hg) ∘ (universalReducedHaarMap μ f hf) := by
    refine (denseRange_universalRegularHaarComparison α μ).equalizer
      (continuous_universalReducedHaarMap μ (g.comp f) hgf)
      ((continuous_universalReducedHaarMap μ g hg).comp (continuous_universalReducedHaarMap μ f hf)) ?_
    funext a
    calc
      _ = universalRegularHaarComparison γ μ (gfL a) := universalReducedHaarMap_apply μ (g.comp f) hgf a
      _ = universalRegularHaarComparison γ μ (gL (fL a)) := congrArg (universalRegularHaarComparison γ μ) (hL a)
      _ = universalReducedHaarMap μ g hg (universalRegularHaarComparison β μ (fL a)) :=
        (universalReducedHaarMap_apply μ g hg (fL a)).symm
      _ = _ := congrArg (universalReducedHaarMap μ g hg) (universalReducedHaarMap_apply μ f hf a).symm
  apply NonUnitalStarAlgHom.ext
  exact congrFun hEq

end Bost.LocallyCompact

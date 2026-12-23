module

public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.Analytic.NonUnitalKFunctoriality
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.NonUnitalK
  Bost.Analytic.RelativeK Bost.TopK.K Bost.TopK.map

open Bost.Analytic Bost.LocallyCompact Bost.TopK OAI.WeakPureInfiniteness
open MeasureTheory MeasureTheory.Measure

namespace Bost.Almost

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    {B D : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
    {α : IsometricAction ℂ G B} {β : IsometricAction ℂ G D}
    [α.StronglyContinuous] [β.StronglyContinuous]

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]

private theorem subsingleton_of_addRetract {X Y : Type*} [AddZeroClass X] [AddZeroClass Y]
    (f : X →+ Y) (g : Y →+ X) (h : g.comp f = AddMonoidHom.id X) (hy : Subsingleton Y) : Subsingleton X := by
  have hleft (x : X) : g (f x) = x := DFunLike.congr_fun h x
  exact ⟨fun a b => (hleft a).symm.trans ((congrArg g (hy.elim (f a) (f b))).trans (hleft b))⟩

theorem vanishingK_of_coefficientInverse
    (f : B →⋆ₙₐ[ℂ] D) (g : D →⋆ₙₐ[ℂ] B) (hg : Function.LeftInverse g f)
    (hF : ∀ u b, f (α u b) = β u (f b))
    (hG : ∀ u d, g (β u d) = α u (g d))
    (h : ∀ j : ℤ, Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct β μ) j)) :
    ∀ j : ℤ, Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct α μ) j) := by
  let f' := f.toNonUnitalAlgHom
  let g' := g.toNonUnitalAlgHom
  let hf' : Continuous f' := nonUnitalStarHom_continuous f
  let hg' : Continuous g' := nonUnitalStarHom_continuous g
  let F := HaarCrossedProduct.mapCoefficients (μ := μ) f' hf' hF
  let H := HaarCrossedProduct.mapCoefficients (μ := μ) g' hg' hG
  have hF' : Continuous F := HaarCrossedProduct.continuous_mapCoefficients f' hf' hF
  have hH' : Continuous H := HaarCrossedProduct.continuous_mapCoefficients g' hg' hG
  have hfg : H.comp F = NonUnitalAlgHom.id ℂ (HaarCrossedProduct α μ) := by
    rw [← HaarCrossedProduct.mapCoefficients_comp f' g' hf' hg' hF hG]
    have he : g'.comp f' = NonUnitalAlgHom.id ℂ B := NonUnitalAlgHom.ext hg
    exact (HaarCrossedProduct.mapCoefficients_congr (μ := μ) he _ continuous_id _ (fun _ _ => rfl)).trans
      (HaarCrossedProduct.mapCoefficients_id (α := α) (μ := μ))
  intro j
  let Fk := nonUnitalKComparisonMap F hF' j
  let Hk := nonUnitalKComparisonMap H hH' j
  have he : Hk.comp Fk = AddMonoidHom.id _ :=
    (nonUnitalKComparisonMap_comp j F H hF' hH' (hH'.comp hF')).symm.trans
      ((nonUnitalKComparisonMap_congr j hfg _ continuous_id).trans
        (nonUnitalKComparisonMap_id j continuous_id))
  exact subsingleton_of_addRetract Fk Hk he (h j)

end Bost.Almost

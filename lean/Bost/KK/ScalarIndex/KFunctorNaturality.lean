module

public import Bost.KK.ScalarIndex.KFunctor

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.KK.ScalarIndex

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]


theorem scalarKMap_ofHom {X Y : Obj.{u} 𝕜 singletonGroup} (f : EquivHom X Y) :
    scalarKMap (ofHom f) = nonUnitalKComparisonMap f.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous f) 0 := by
  let g := nonUnitalKComparisonMap (Criterion.Haar.crossed singletonMeasure f)
    (Criterion.Haar.continuous_crossed singletonMeasure f) 0
  let fK := nonUnitalKComparisonMap f.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous f) 0
  let eX := singletonKEquiv X 0
  let eY := singletonKEquiv Y 0
  have hdesc : Criterion.Haar.descend singletonMeasure (ofHom f)=g := Criterion.Haar.liftK_ofHom singletonMeasure 0 f
  have hn := nonUnitalKComparisonMap_natural 0 (Criterion.Haar.crossed singletonMeasure f)
    f.toHom.toNonUnitalAlgHom (singletonEval X) (singletonEval Y)
    (Criterion.Haar.continuous_crossed singletonMeasure f) (Criterion.Haar.continuous f)
    (singletonEval_isometry X).continuous (singletonEval_isometry Y).continuous (singletonEval_natural f)
  apply AddMonoidHom.ext
  intro z
  let z₀ := eX.symm z
  have h : eY (g z₀)=fK (eX z₀) := by
    exact DFunLike.congr_fun hn z₀
  have hz : eX z₀=z := eX.apply_symm_apply z
  rw [scalarKMap_apply,hdesc]
  change eY (g z₀)=fK z
  exact h.trans (congrArg fK hz)

end Bost.KK.ScalarIndex

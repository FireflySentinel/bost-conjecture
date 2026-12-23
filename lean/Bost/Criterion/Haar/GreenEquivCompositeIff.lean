module

public import Bost.Criterion.Haar.GreenEquivK
public import Bost.Criterion.Haar.GreenEquivIffOf

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe w

theorem compositeK_eq_iff {C C' C'' Λ : Type w} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra C']
    [NonUnitalCStarAlgebra C''] [NonUnitalCStarAlgebra Λ] {S : NonUnitalStarSubalgebra ℂ C}
    {hS : IsClosed (S : Set C)} {T : NonUnitalStarSubalgebra ℂ C'} {hT : IsClosed (T : Set C')}
    {U : NonUnitalStarSubalgebra ℂ C''} {hU : IsClosed (U : Set C'')}
    [BottData ℂ] [NeZero (BottData.d ℂ)]
    (c : NonUnitalK ℂ (I := ClosedSub S hS) 0 ≃+ NonUnitalK ℂ (I := Λ) 0)
    (d : NonUnitalK ℂ (I := ClosedSub T hT) 0 ≃+ NonUnitalK ℂ (I := Λ) 0)
    (m : ClosedSub U hU →⋆ₙₐ[ℂ] ClosedSub T hT) (hm : Bijective m)
    (b : ClosedSub S hS →⋆ₙₐ[ℂ] Λ) (b' : ClosedSub T hT →⋆ₙₐ[ℂ] Λ)
    (hc : ∀ x, c x = nonUnitalKComparisonMap b.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom b) 0 x)
    (hd : ∀ y, d y = nonUnitalKComparisonMap b'.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom b') 0 y) (x y) :
    compositeK c d m hm x = y ↔
      (letI := closedSubalgebraCStar S hS
       letI := closedSubalgebraCStar U hU
       nonUnitalKComparisonMap (b.comp (toClosedSubHom S hS)).toNonUnitalAlgHom
           (continuous_nonUnitalCStarHom (b.comp (toClosedSubHom S hS))) 0 x =
         nonUnitalKComparisonMap (b'.comp (m.comp (toClosedSubHom U hU))).toNonUnitalAlgHom
           (continuous_nonUnitalCStarHom (b'.comp (m.comp (toClosedSubHom U hU)))) 0 y) := by
  let := closedSubalgebraCStar S hS
  let := closedSubalgebraCStar U hU
  delta compositeK toClosedSubK
  exact chain_eq_iff.{w} (toClosedSubHom S hS) (toClosedSubHom U hU) m b b'
    (starHomKEquiv (toClosedSubHom S hS) (toClosedSubHom_bijective S hS))
    (fun x => starHomKEquiv_apply _ _ x)
    (starHomKEquiv (toClosedSubHom U hU) (toClosedSubHom_bijective U hU))
    (fun y => starHomKEquiv_apply _ _ y)
    (starHomKEquiv m hm) (fun y => starHomKEquiv_apply m hm y) c hc d hd x y

end Bost.Criterion.Haar.Green

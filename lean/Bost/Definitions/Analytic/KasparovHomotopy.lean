module

public import Definitions.Analytic.KasparovPathAction

@[expose] public section

noncomputable section

open scoped unitInterval

namespace Bost.Analytic

universe w

section PathData

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

structure KasparovFiberEvaluation (P : KasparovCycle.{w} α (sectionAction (J := I) β))
    (t : I) (c : KasparovCycle.{w} α β) where
  map : P.E.hilbert.V →L[𝕜] c.E.hilbert.V
  dense : DenseRange map
  right (x : P.E.hilbert.V) (b : C(I, B)) : map (P.E.hilbert.right b x) = c.E.hilbert.right (b t) (map x)
  inner (x y : P.E.hilbert.V) : c.E.hilbert.inner (map x) (map y) = P.E.hilbert.inner x y t
  action (g : G) (x : P.E.hilbert.V) : map (P.E.act g x) = c.E.act g (map x)
  grading (x : P.E.hilbert.V) : map (P.grading.val x) = c.grading.val (map x)
  representation (a : A) (x : P.E.hilbert.V) : map (P.representation a x) = c.representation a (map x)
  operator (x : P.E.hilbert.V) : map (P.operator.val x) = c.operator.val (map x)

end PathData

end Bost.Analytic

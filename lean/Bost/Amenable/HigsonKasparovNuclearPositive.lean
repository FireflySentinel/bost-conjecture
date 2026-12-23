module

public import Bost.Amenable.CompletelyPositiveLifting

@[expose] public section

open OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance positiveRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

theorem completelyPositive_of_injective {A B D : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (f : D →L[ℂ] A) (c : D →L[ℂ] B) (ι : A →⋆ₙₐ[ℂ] B) (hι : Function.Injective ι)
    (hc : CompletelyPositive c) (h : ∀ d, ι (f d) = c d) : CompletelyPositive f := by
  intro m M hM
  refine nonneg_of_map_nonneg (CStarMatrix.mapₙₐ ι) ?_ ?_
  · intro P Q hPQ
    apply CStarMatrix.ext
    intro i j
    exact hι (congrArg (fun R : CStarMatrix (Fin m) (Fin m) B => R i j) hPQ)
  have he : CStarMatrix.mapₙₐ ι (CStarMatrix.ofMatrix fun i j => f (M i j)) =
      CStarMatrix.ofMatrix fun i j => c (M i j) := by
    apply CStarMatrix.ext
    intro i j
    exact h _
  rw [he]
  exact hc m M hM

end Bost.Amenable.HigsonKasparov.Lifting

module

public import Bost.Criterion.Simplicial.Theory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

section Representative

variable {K : Type v} [Group K] {W' : Type} [MulAction K W'] (E' : Ambient K W')
  [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
  [SecondCountableTopology K] [TopologicalSpace W'] [DiscreteTopology W'] [Countable W']
  [ContinuousSMul K W'] {T : Type (max u v)} [TopologicalSpace T] [T2Space T]
  [LocallyCompactSpace T] [SecondCountableTopology T] [MulAction K T] [ContinuousSMul K T]
  [ProperSMul K T] (C : Obj.{max u v} ℂ K) (hexK : PairExcision.{max u v,v} K)
  (W : Stratum K W')

theorem boundaryMap_of (j : ℤ) (X : Total (G := K) E' (S := T))
    (y : (system E' (S := T) W.top).obj X ⟶ coefficient C j) :
    boundaryMap E' C hexK W j (AddCommGroup.DirectLimit.of
        (fun l => ((system E' (S := T) W.top).obj l ⟶ coefficient C j))
        ((system E' W.top).precompose _) X y) =
      AddCommGroup.DirectLimit.of
        (fun l => ((system E' (S := T) W.small).obj l ⟶ coefficient C (j+1)))
        ((system E' W.small).precompose _) X
        ((thirdMap E' W hexK X ≫ y⟦(1 : ℤ)⟧') ≫ (coefficientShift C j).inv) := by
  have b : (skeletonTriangles E' (S := T) W hexK).boundary (coefficient C j)
        (AddCommGroup.DirectLimit.of
          (fun l => ((system E' (S := T) W.top).obj l ⟶ coefficient C j))
          ((system E' W.top).precompose _) X y) =
      AddCommGroup.DirectLimit.of
        (fun l => ((system E' (S := T) W.small).obj l ⟶ (coefficient C j)⟦(1 : ℤ)⟧))
        ((system E' W.small).precompose _) X
        ((skeletonTriangles E' (S := T) W hexK).third X ≫ y⟦(1 : ℤ)⟧') :=
    AddCommGroup.DirectLimit.map_apply_of _ _ _
  refine (congrArg ((system E' (S := T) W.small).post (coefficientShift C j).inv) b).trans ?_
  exact InverseSystem.post_of _ _ _ _

end Representative

end Bost.Simplicial

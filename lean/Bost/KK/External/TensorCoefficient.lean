module

public import Bost.KK.External.TensorAlgebra
public import Bost.KK.External.IsometricStarEquiv

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u v


variable {X : Type*} [NonUnitalCStarAlgebra X] [Small.{u} X]

def shrinkCoefficientEquiv : IsometricStarAlgebraEquiv ℂ X (SmallCStar.{u} X) :=
  isometricStarEquivOfInverse (shrinkUp.{u} (X := X)) (shrinkDown.{u} (X := X))
    (fun x => shrinkEquiv.apply_symm_apply x) (fun x => shrinkEquiv.symm_apply_apply x)

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace N]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

omit [TopologicalSpace G] [α.StronglyContinuous] [ν.StronglyContinuous] in
theorem shrinkDown_equivariant (g : G) (a : Tensor A N) :
    shrinkDown (tensorAction α ν g a) = minimalAction α ν g (shrinkDown a) :=
  shrinkEquiv.apply_symm_apply _

omit [TopologicalSpace G] [ν.StronglyContinuous] in
theorem shrinkCoefficientEquiv_equivariant (g : G) (b : MinimalTensor B N) :
    (shrinkCoefficientEquiv.{u}).toLinearIsometryEquiv (minimalAction β ν g b) =
      tensorAction β ν g ((shrinkCoefficientEquiv.{u}).toLinearIsometryEquiv b) := by
  change shrinkEquiv.symm (minimalAction β ν g b) = shrinkEquiv.symm (minimalAction β ν g (shrinkEquiv (shrinkEquiv.symm b : Tensor B N)))
  rw [Equiv.apply_symm_apply]

end Bost.KK.External

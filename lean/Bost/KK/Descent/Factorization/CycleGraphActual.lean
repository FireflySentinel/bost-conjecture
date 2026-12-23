module

public import Bost.KK.Descent.Factorization.CycleGraphMap
public import Bost.KK.Descent.Factorization.CycleGraphPush
public import Bost.KK.Descent.Factorization.CycleGraphPullback
public import Bost.KK.Descent.Factorization.CycleGraphEvenStandard

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y Y' : Obj.{u} 𝕜 G}

set_option backward.isDefEq.respectTransparency true

def pushAddedEvenGraphData (c : X.Cycle Y) (d : X.Cycle Y') (g : EquivHom Y Y')
    (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle) :
    CycleGraphMapData c (addEvenStandard d) (EquivHom.id X) := by
  have h : (EquivHom.id X).comp (EquivHom.id X) = EquivHom.id X := EquivHom.ext (fun _ => rfl)
  exact h ▸ (pushGraphData c d g w).comp (addEvenGraphData d)

def pullbackEvenStandard (c : X'.Cycle Y) (s : EvenStandard c) (f : EquivHom X X') :
    EvenStandard (c.homPullback f.toHom f.norm_le f.equivariant) where
  create := s.create
  annihilate := s.annihilate
  adjoint := s.adjoint
  annihilate_create := s.annihilate_create
  create_equivariant := s.create_equivariant
  annihilate_equivariant := s.annihilate_equivariant
  even := s.even

end Bost.KK.Factorization

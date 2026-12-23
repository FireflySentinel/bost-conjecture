module

public import Bost.KK.Excision.Splitting
public import Bost.KK.Excision.Commutator
public import Bost.KK.Object

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic
open scoped CStarAlgebra

namespace Bost.KK.Excision.SemiSplit

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance moduleOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance moduleStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def core : Core J.alg.carrier A.alg.carrier Q.alg.carrier where
  i := i.toHom
  p := p.toHom
  lift := E.lift
  injective := E.injective
  exact := E.exact
  proj_lift := E.proj_lift
  norm_lift := E.norm_lift
  positive := E.positive

def actions : E.core.Actions G where
  β := J.alg.action
  α := A.alg.action
  γ := Q.alg.action
  βcontinuous := J.continuous
  γcontinuous := Q.continuous
  βstar := J.admissible.1
  γstar := Q.admissible.1
  i_action g j := i.equivariant g j
  lift_action := E.lift_action

abbrev dilation : EquivariantHilbertModule J.alg.action := E.core.equivariant E.actions

instance : E.dilation.StronglyContinuous := E.core.equivariant_continuous E.actions

instance : TopologicalSpace.SeparableSpace E.dilation.hilbert.V := E.core.separableSpace

end Bost.KK.Excision.SemiSplit

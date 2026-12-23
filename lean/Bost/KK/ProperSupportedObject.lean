module

public import Bost.KK.Object
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

universe u v

structure ProperSupportedObject (G : Type v) [Group G] [TopologicalSpace G] where
  obj : Bost.KK.Obj.{u} ℂ G
  space : Type u
  [topology : TopologicalSpace space]
  [t2 : T2Space space]
  [lc : LocallyCompactSpace space]
  [secondCountable : SecondCountableTopology space]
  [action : MulAction G space]
  [continuousAction : ContinuousSMul G space]
  [properAction : ProperSMul G space]
  centerHom : C₀(space,ℂ) →⋆ₙₐ[ℂ] obj.alg.carrier
  central (f : C₀(space,ℂ)) (a : obj.alg.carrier) : Commute (centerHom f) a
  nondegenerate : Dense {a : obj.alg.carrier | ∃ f b, centerHom f*b=a}
  equivariant (g : G) (f : C₀(space,ℂ)) :
    ∀ f' : C₀(space,ℂ), (∀ x, f' x=f (g⁻¹ • x)) → obj.alg.action g (centerHom f)=centerHom f'

attribute [instance] ProperSupportedObject.topology ProperSupportedObject.t2 ProperSupportedObject.lc
  ProperSupportedObject.secondCountable ProperSupportedObject.action ProperSupportedObject.continuousAction ProperSupportedObject.properAction

end Bost.Amenable.HigsonKasparov

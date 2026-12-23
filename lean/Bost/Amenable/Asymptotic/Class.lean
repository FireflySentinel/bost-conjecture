module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Criterion.Universal.CompactAlgebra
public import Bost.KK.HomomorphismHomotopy

@[expose] public section

noncomputable section
open Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

structure HilbertObj (B : Obj.{u} ℂ G) where
  module : EquivariantHilbertModule.{u} B.alg.action
  [continuous : module.StronglyContinuous]
  [separable : SeparableSpace module.hilbert.V]

attribute [instance] HilbertObj.continuous HilbertObj.separable

abbrev HilbertObj.compacts {B : Obj.{u} ℂ G} (E : HilbertObj B) : Obj.{u} ℂ G := compactObj E.module

structure ModuleFiber {B : Obj.{u} ℂ G} (P : HilbertObj B.path) (t : I) (E : HilbertObj B) where
  map : P.module.hilbert.V →L[ℂ] E.module.hilbert.V
  dense : DenseRange map
  right (x : P.module.hilbert.V) (b : C(I, B.alg.carrier)) :
    map (P.module.hilbert.right b x) = E.module.hilbert.right (b t) (map x)
  inner (x y : P.module.hilbert.V) :
    E.module.hilbert.inner (map x) (map y) = (show C(I, B.alg.carrier) from P.module.hilbert.inner x y) t
  action (g : G) (x : P.module.hilbert.V) : map (P.module.act g x) = E.module.act g (map x)

structure ModuleCycle (A B : Obj.{u} ℂ G) where
  target : HilbertObj B
  morphism : AsymptoticMorphism A.alg.action target.compacts.alg.action

structure ModuleHomotopy {A B : Obj.{u} ℂ G} (c d : ModuleCycle A B) where
  path : ModuleCycle A B.path
  start : ModuleFiber path.target 0 c.target
  finish : ModuleFiber path.target 1 d.target
  start_map (t : Set.Ici (1 : ℝ)) (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (show compact c.target.module from c.morphism.map t a).val.val (start.map x) =
      start.map ((show compact path.target.module from path.morphism.map t a).val.val x)
  finish_map (t : Set.Ici (1 : ℝ)) (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (show compact d.target.module from d.morphism.map t a).val.val (finish.map x) =
      finish.map ((show compact path.target.module from path.morphism.map t a).val.val x)

def moduleHomotopySetoid (A B : Obj.{u} ℂ G) : Setoid (ModuleCycle A B) where
  r := Relation.EqvGen fun c d => Nonempty (ModuleHomotopy c d)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev Classes (A B : Obj.{u} ℂ G) := Quotient (moduleHomotopySetoid A B)

end Bost.Asymptotic

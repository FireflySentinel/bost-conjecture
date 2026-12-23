module

public import Bost.Amenable.Asymptotic.Class

@[expose] public section

noncomputable section
open TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

structure OddCycle (A B : Obj.{u} ℂ G) where
  target : HilbertObj B
  representation : A.alg.carrier →⋆ₙₐ[ℂ] target.module.hilbert.adjointable
  representation_equivariant (g : G) (a : A.alg.carrier) :
    target.module.translate g (representation a) = representation (A.alg.action g a)
  operator : target.module.hilbert.adjointable
  compact_adjoint (a : A.alg.carrier) :
    (representation a * (star operator - operator)).val ∈ target.module.hilbert.compactOperators
  compact_square (a : A.alg.carrier) :
    (representation a * (operator * operator - operator)).val ∈ target.module.hilbert.compactOperators
  compact_translate (g : G) (a : A.alg.carrier) :
    (representation a * (target.module.translate g operator - operator)).val ∈
      target.module.hilbert.compactOperators
  compact_commutator (a : A.alg.carrier) :
    (representation a * operator - operator * representation a).val ∈
      target.module.hilbert.compactOperators
  continuous_translate (a : A.alg.carrier) :
    Continuous fun g : G => representation a * (target.module.translate g operator - operator)

structure EvenCycle (A B : Obj.{u} ℂ G) where
  target : HilbertObj B
  representation : A.alg.carrier →⋆ₙₐ[ℂ] target.module.hilbert.adjointable
  representation_equivariant (g : G) (a : A.alg.carrier) :
    target.module.translate g (representation a) = representation (A.alg.action g a)
  operator : target.module.hilbert.adjointable
  compact_isometry (a : A.alg.carrier) :
    (representation a * (star operator * operator - 1)).val ∈ target.module.hilbert.compactOperators
  compact_coisometry (a : A.alg.carrier) :
    (representation a * (operator * star operator - 1)).val ∈ target.module.hilbert.compactOperators
  compact_translate (g : G) (a : A.alg.carrier) :
    (representation a * (target.module.translate g operator - operator)).val ∈
      target.module.hilbert.compactOperators
  compact_commutator (a : A.alg.carrier) :
    (representation a * operator - operator * representation a).val ∈
      target.module.hilbert.compactOperators
  continuous_translate (a : A.alg.carrier) :
    Continuous fun g : G => representation a * (target.module.translate g operator - operator)

structure OddHomotopy {A B : Obj.{u} ℂ G} (c d : OddCycle A B) where
  path : OddCycle A B.path
  start : ModuleFiber path.target 0 c.target
  finish : ModuleFiber path.target 1 d.target
  start_representation (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (c.representation a).val (start.map x) = start.map ((path.representation a).val x)
  finish_representation (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (d.representation a).val (finish.map x) = finish.map ((path.representation a).val x)
  start_operator (x : path.target.module.hilbert.V) :
    c.operator.val (start.map x) = start.map (path.operator.val x)
  finish_operator (x : path.target.module.hilbert.V) :
    d.operator.val (finish.map x) = finish.map (path.operator.val x)

structure EvenHomotopy {A B : Obj.{u} ℂ G} (c d : EvenCycle A B) where
  path : EvenCycle A B.path
  start : ModuleFiber path.target 0 c.target
  finish : ModuleFiber path.target 1 d.target
  start_representation (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (c.representation a).val (start.map x) = start.map ((path.representation a).val x)
  finish_representation (a : A.alg.carrier) (x : path.target.module.hilbert.V) :
    (d.representation a).val (finish.map x) = finish.map ((path.representation a).val x)
  start_operator (x : path.target.module.hilbert.V) :
    c.operator.val (start.map x) = start.map (path.operator.val x)
  finish_operator (x : path.target.module.hilbert.V) :
    d.operator.val (finish.map x) = finish.map (path.operator.val x)

def oddHomotopySetoid (A B : Obj.{u} ℂ G) : Setoid (OddCycle A B) where
  r := Relation.EqvGen fun c d => Nonempty (OddHomotopy c d)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

def evenHomotopySetoid (A B : Obj.{u} ℂ G) : Setoid (EvenCycle A B) where
  r := Relation.EqvGen fun c d => Nonempty (EvenHomotopy c d)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev OddClasses (A B : Obj.{u} ℂ G) := Quotient (oddHomotopySetoid A B)

abbrev EvenClasses (A B : Obj.{u} ℂ G) := Quotient (evenHomotopySetoid A B)

end Bost.Asymptotic

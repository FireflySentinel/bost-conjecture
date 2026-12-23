module

public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.KK.Suspension
public import Bost.KK.SuspensionCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Change

variable {B C : Obj.{u} ℂ G} (e : IsometricStarAlgebraEquiv ℂ B.alg.carrier C.alg.carrier)
  (he : ∀ (g : G) (b : B.alg.carrier),
    e.toLinearIsometryEquiv (B.alg.action g b) = C.alg.action g (e.toLinearIsometryEquiv b))

abbrev HilbertObj.changeCoefficients (E : HilbertObj B) : HilbertObj C where
  module := E.module.changeCoefficients e he
  continuous := ⟨fun x => E.continuous.continuous_orbit x⟩
  separable := E.separable

def HilbertObj.changeAdjointable (E : HilbertObj B) :
    E.module.hilbert.adjointable →⋆ₐ[ℂ] (E.changeCoefficients e he).module.hilbert.adjointable where
  toFun := E.module.hilbert.changeCoefficientsAdjointable e
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' T := Subtype.ext (E.module.hilbert.changeCoefficientsAdjointable_star_val e T).symm

theorem HilbertObj.changeAdjointable_mem (E : HilbertObj B) {T : E.module.hilbert.adjointable}
    (hT : T.val ∈ E.module.hilbert.compactOperators) :
    (E.changeAdjointable e he T).val ∈
      (E.changeCoefficients e he).module.hilbert.compactOperators :=
  (E.module.hilbert.changeCoefficients_compactOperators e).symm ▸ hT

variable {A : Obj.{u} ℂ G}

def EvenCycle.changeCoefficients (c : EvenCycle A B) : EvenCycle A C where
  target := c.target.changeCoefficients e he
  representation := (NonUnitalStarAlgHom.ofClass (c.target.changeAdjointable e he)).comp
    c.representation
  representation_equivariant g a := Subtype.ext
    (show (c.target.module.translate g (c.representation a)).val =
        (c.representation (A.alg.action g a)).val from
      congrArg Subtype.val (c.representation_equivariant g a))
  operator := c.target.changeAdjointable e he c.operator
  compact_isometry a := by
    rw [← map_star (c.target.changeAdjointable e he)]
    exact c.target.changeAdjointable_mem e he (c.compact_isometry a)
  compact_coisometry a := by
    rw [← map_star (c.target.changeAdjointable e he)]
    exact c.target.changeAdjointable_mem e he (c.compact_coisometry a)
  compact_translate g a := c.target.changeAdjointable_mem e he (c.compact_translate g a)
  compact_commutator a := c.target.changeAdjointable_mem e he (c.compact_commutator a)
  continuous_translate a :=
    Continuous.subtype_mk (continuous_subtype_val.comp (c.continuous_translate a)) _

def OddCycle.changeCoefficients (c : OddCycle A B) : OddCycle A C where
  target := c.target.changeCoefficients e he
  representation := (NonUnitalStarAlgHom.ofClass (c.target.changeAdjointable e he)).comp
    c.representation
  representation_equivariant g a := Subtype.ext
    (show (c.target.module.translate g (c.representation a)).val =
        (c.representation (A.alg.action g a)).val from
      congrArg Subtype.val (c.representation_equivariant g a))
  operator := c.target.changeAdjointable e he c.operator
  compact_adjoint a := by
    rw [← map_star (c.target.changeAdjointable e he)]
    exact c.target.changeAdjointable_mem e he (c.compact_adjoint a)
  compact_square a := c.target.changeAdjointable_mem e he (c.compact_square a)
  compact_translate g a := c.target.changeAdjointable_mem e he (c.compact_translate g a)
  compact_commutator a := c.target.changeAdjointable_mem e he (c.compact_commutator a)
  continuous_translate a :=
    Continuous.subtype_mk (continuous_subtype_val.comp (c.continuous_translate a)) _

end Change

end Bost.Asymptotic

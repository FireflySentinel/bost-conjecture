module

public import Bost.Amenable.Asymptotic.SymbolMiddle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolOuter1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance symbolOuter2 :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def symbolOperator (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    (outerModule.{u} G).module.hilbert.adjointable :=
  fieldHom (innerModule.{u} G).double (matrixFamily (innerModule.{u} G)
    (middleFamily G (M 0 0)) (middleFamily G (M 0 1)) (middleFamily G (M 1 0))
    (middleFamily G (M 1 1)))

theorem symbolOperator_mul (M M' : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G (M * M') = symbolOperator G M * symbolOperator G M' := by
  refine Eq.trans ?_ (map_mul (fieldHom (innerModule.{u} G).double) _ _)
  refine congrArg (fieldHom (innerModule.{u} G).double) ?_
  rw [matrixFamily_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, middleFamily_add, middleFamily_mul]

theorem symbolOperator_star (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G (star M) = star (symbolOperator G M) := by
  refine Eq.trans ?_ (map_star (fieldHom (innerModule.{u} G).double) _)
  refine congrArg (fieldHom (innerModule.{u} G).double) ?_
  rw [matrixFamily_star]
  simp only [Matrix.star_apply, middleFamily_star]

theorem symbolOperator_add (M M' : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G (M + M') = symbolOperator G M + symbolOperator G M' := by
  refine Eq.trans ?_ (map_add (fieldHom (innerModule.{u} G).double) _ _)
  refine congrArg (fieldHom (innerModule.{u} G).double) ?_
  refine BoundedContinuousFunction.ext fun x => ?_
  simp only [matrixFamily, Matrix.add_apply, middleFamily_add, map_add,
    BoundedContinuousFunction.add_apply]
  abel

theorem symbolOperator_one : symbolOperator.{u} G 1 = 1 := by
  refine Eq.trans ?_ (map_one (fieldHom (innerModule.{u} G).double))
  refine congrArg (fieldHom (innerModule.{u} G).double) ?_
  refine Eq.trans ?_ (matrixFamily_one (innerModule.{u} G))
  have h0 : middleFamily.{u} G 0 = 0 := by
    have h := middleFamily_add.{u} G 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), middleFamily_one, h0]

end Bost.Asymptotic

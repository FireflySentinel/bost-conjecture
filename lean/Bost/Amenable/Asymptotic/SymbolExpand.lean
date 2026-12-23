module

public import Bost.Amenable.Asymptotic.SymbolCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

section Ring

variable {R : Type*} [CommRing R] [StarRing R] (a b : R)

theorem quaternionFull_first : quaternionFull a b 0 0 = 0 := rfl

theorem quaternionFull_upper : quaternionFull a b 0 1 = star (quaternionBlock a b) := rfl

theorem quaternionFull_lower : quaternionFull a b 1 0 = quaternionBlock a b := rfl

theorem quaternionFull_last : quaternionFull a b 1 1 = 0 := rfl

omit [StarRing R] in
theorem quaternionGrade_first :
    (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) 0 0 = 1 := rfl

omit [StarRing R] in
theorem quaternionGrade_upper :
    (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) 0 1 = 0 := rfl

omit [StarRing R] in
theorem quaternionGrade_lower :
    (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) 1 0 = 0 := rfl

omit [StarRing R] in
theorem quaternionGrade_last :
    (quaternionGrade : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)) 1 1 = -1 := rfl

end Ring

variable (G : Type v) [Group G] [TopologicalSpace G]

theorem symbolOperator_unfold
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G M = fieldHom (innerModule.{u} G).double (matrixFamily (innerModule.{u} G)
      (middleFamily G (M 0 0)) (middleFamily G (M 0 1)) (middleFamily G (M 1 0))
      (middleFamily G (M 1 1))) := rfl

theorem symbolFullOp_expand (a b : SymbolRing) :
    symbolFullOp.{u} G a b = fieldHom (innerModule.{u} G).double
      (matrixFamily (innerModule.{u} G) (middleFamily G 0)
        (middleFamily G (star (quaternionBlock a b))) (middleFamily G (quaternionBlock a b))
        (middleFamily G 0)) := by
  refine (symbolOperator_unfold G (quaternionFull a b)).trans ?_
  rw [quaternionFull_first (R := SymbolRing), quaternionFull_upper (R := SymbolRing),
    quaternionFull_lower (R := SymbolRing), quaternionFull_last (R := SymbolRing)]

theorem symbolGradeOp_expand :
    symbolGradeOp.{u} G = fieldHom (innerModule.{u} G).double
      (matrixFamily (innerModule.{u} G) (middleFamily G 1) (middleFamily G 0)
        (middleFamily G 0) (middleFamily G (-1))) := by
  refine (symbolOperator_unfold G quaternionGrade).trans ?_
  rw [quaternionGrade_first (R := SymbolRing), quaternionGrade_upper (R := SymbolRing),
    quaternionGrade_lower (R := SymbolRing), quaternionGrade_last (R := SymbolRing)]

end Bost.Asymptotic

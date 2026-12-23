module

public import Bost.Amenable.Asymptotic.RhoSymbolCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoSymbolOuter1 : Fact (IsCStar ℂ (plane2.{u} G).susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.admissible.2.1⟩

local instance rhoSymbolOuter2 :
    CStarAlgebra (innerModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (innerModule.{u} G).module.hilbert

def rhoSymmetry : (innerModule.{u} G).module.hilbert.adjointable :=
  fieldHom (unitModule.{u} G).double
    (rhoUnitProjection G + star (rhoUnitProjection G) - 1)

theorem rhoSymmetry_star : star (rhoSymmetry.{u} G) = rhoSymmetry G := by
  refine (map_star (fieldHom (unitModule.{u} G).double) _).symm.trans ?_
  refine congrArg (fieldHom (unitModule.{u} G).double) ?_
  rw [star_sub, star_add, star_star]
  exact congrArg₂ (fun a b => a - b) (add_comm _ _)
    (BoundedContinuousFunction.ext fun _ => star_one _)

theorem rhoSymmetry_eq :
    rhoSymmetry.{u} G =
      fieldHom (unitModule.{u} G).double (rhoUnitProjection G) +
        star (fieldHom (unitModule.{u} G).double (rhoUnitProjection G)) - 1 := by
  rw [rhoSymmetry, map_sub, map_add, map_star, map_one]

theorem suspendedOperatorAt_matrix
    (Φ : (innerModule.{u} G).module.hilbert.adjointable) (t : openCube 1) (c s : ℂ)
    (hc : c = cosineWeight t) (hs : s = sineWeight t) :
    suspendedOperatorAt (innerModule.{u} G).module.hilbert Φ t =
      matrixOp (innerModule.{u} G) 0 (c • Φ + (I * s) • 1) (c • Φ - (I * s) • 1) 0 := by
  subst hc
  subst hs
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  rw [matrixOp_apply]
  apply SumSpace.ext
  · change cosineWeight t • Φ.val z.2 + sineWeight t • (I • z.2) =
      0 + (cosineWeight t • Φ.val z.2 + (I * sineWeight t) • z.2)
    rw [zero_add, smul_smul, mul_comm (sineWeight t)]
  · change cosineWeight t • Φ.val z.1 + sineWeight t • (I • -z.1) =
      (cosineWeight t • Φ.val z.1 - (I * sineWeight t) • z.1) + 0
    rw [add_zero, smul_smul, smul_neg, mul_comm (sineWeight t), ← sub_eq_add_neg]

theorem innerOp_zero : innerOp.{u} G 0 = 0 := by
  have h := innerOp_add.{u} G 0 0
  have e : innerOp.{u} G (0 + 0) = innerOp G 0 := congrArg (innerOp G) (add_zero 0)
  exact left_eq_add.mp (e.symm.trans h)

end Bost.Asymptotic

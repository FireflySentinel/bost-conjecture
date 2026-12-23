module

public import Bost.Amenable.Asymptotic.RhoSymbolValue

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoSymbolFull1 : Fact (IsCStar ℂ (plane2.{u} G).susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.admissible.2.1⟩

local instance rhoSymbolFull2 :
    CStarAlgebra (innerModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (innerModule.{u} G).module.hilbert

theorem middleFamily_zero_apply (y : openCube 1) : middleFamily.{u} G 0 y = 0 :=
  (congrArg (innerOp.{u} G) (map_zero (symbolEval y).mapMatrix)).trans (innerOp_zero G)

theorem symbolFullOp_value (y : openCube 1) :
    matrixOp (innerModule.{u} G) (middleFamily G 0 y)
        (middleFamily G (star (quaternionBlock rhoAlpha rhoBeta)) y)
        (middleFamily G (quaternionBlock rhoAlpha rhoBeta) y) (middleFamily G 0 y) =
      suspendedOperatorAt (innerModule.{u} G).module.hilbert (rhoSymmetry G) y := by
  rw [suspendedOperatorAt_matrix G (rhoSymmetry G) y _ _ rfl rfl, middleFamily_zero_apply,
    (middleFamily_rho G y).1, (middleFamily_rho G y).2]

end Bost.Asymptotic

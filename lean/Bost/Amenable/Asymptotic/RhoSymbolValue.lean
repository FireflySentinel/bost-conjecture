module

public import Bost.Amenable.Asymptotic.RhoSymbolOuter

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoSymbolValue1 : Fact (IsCStar ℂ (plane2.{u} G).susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.admissible.2.1⟩

local instance rhoSymbolValue2 :
    CStarAlgebra (innerModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (innerModule.{u} G).module.hilbert

theorem middleFamily_rho (y : openCube 1) :
    middleFamily.{u} G (quaternionBlock rhoAlpha rhoBeta) y =
        cosineWeight y • rhoSymmetry G - (I * sineWeight y) • 1 ∧
      middleFamily.{u} G (star (quaternionBlock rhoAlpha rhoBeta)) y =
        cosineWeight y • rhoSymmetry G + (I * sineWeight y) • 1 := by
  have h1 : middleFamily.{u} G (quaternionBlock rhoAlpha rhoBeta) y =
      cosineWeight y • rhoSymmetry G - (I * sineWeight y) • 1 :=
    innerOp_rho.{u} G (cosineWeight y) (sineWeight y) y (cosineWeight_apply y) (sineWeight_apply y)
  refine ⟨h1, ?_⟩
  have h2 : middleFamily.{u} G (star (quaternionBlock rhoAlpha rhoBeta)) y =
      star (middleFamily.{u} G (quaternionBlock rhoAlpha rhoBeta) y) := by
    rw [middleFamily_star]
    rfl
  have h3 : star (I * sineWeight y) = -(I * sineWeight y) := by
    rw [star_mul', sineWeight_real]
    change (starRingEnd ℂ) I * sineWeight y = _
    rw [Complex.conj_I, neg_mul]
  rw [h2, h1, star_sub, star_smul, star_smul, star_one, rhoSymmetry_star, cosineWeight_real, h3,
    neg_smul, sub_neg_eq_add]

end Bost.Asymptotic

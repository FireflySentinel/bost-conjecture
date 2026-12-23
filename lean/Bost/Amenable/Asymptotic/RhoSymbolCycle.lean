module

public import Bost.Amenable.Asymptotic.RhoSymbol
public import Bost.Amenable.Asymptotic.SymbolCycle
public import Bost.Amenable.Asymptotic.RhoTwo
public import Bost.KK.Group.CycleEquiv

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoSymbolCycle1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance rhoSymbolCycle2 :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

theorem innerOp_rho (c s : ℂ) (y : openCube 1) (hc : c = cubeCosine y.val)
    (hs : s = cubeSine y.val) :
    innerOp.{u} G (symbolSlice y (quaternionBlock rhoAlpha rhoBeta)) =
      c • fieldHom (unitModule.{u} G).double (rhoUnitProjection G +
        star (rhoUnitProjection G) - 1) - (I * s) • 1 := by
  have e : matrixFamily (unitModule.{u} G)
        (planeFamily G (symbolSlice y (quaternionBlock rhoAlpha rhoBeta) 0 0))
        (planeFamily G (symbolSlice y (quaternionBlock rhoAlpha rhoBeta) 0 1))
        (planeFamily G (symbolSlice y (quaternionBlock rhoAlpha rhoBeta) 1 0))
        (planeFamily G (symbolSlice y (quaternionBlock rhoAlpha rhoBeta) 1 1)) =
      c • (rhoUnitProjection G + star (rhoUnitProjection G) - 1) - (I * s) • 1 := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change matrixOp (unitModule.{u} G)
        (planeHom G ((quaternionBlock rhoAlpha rhoBeta 0 0) y x))
        (planeHom G ((quaternionBlock rhoAlpha rhoBeta 0 1) y x))
        (planeHom G ((quaternionBlock rhoAlpha rhoBeta 1 0) y x))
        (planeHom G ((quaternionBlock rhoAlpha rhoBeta 1 1) y x)) =
      c • (rhoUnitProjection G x + star (rhoUnitProjection G x) - 1) - (I * s) • 1
    have h1 : (1 : (sumModule (unitModule.{u} G).module.hilbert
          (unitModule.{u} G).module.hilbert).adjointable) =
        matrixOp (unitModule.{u} G) 1 0 0 1 := by
      have h := congrArg (fun f => f x) (matrixFamily_one (unitModule.{u} G))
      exact h.symm
    have hadd (a b c d a' b' c' d' : (unitModule.{u} G).module.hilbert.adjointable) :
        matrixOp (unitModule.{u} G) a b c d + matrixOp (unitModule.{u} G) a' b' c' d' =
          matrixOp (unitModule.{u} G) (a + a') (b + b') (c + c') (d + d') := by
      simp only [matrixOp, map_add]
      abel
    have hsmul (t : ℂ) (a b c d : (unitModule.{u} G).module.hilbert.adjointable) :
        t • matrixOp (unitModule.{u} G) a b c d =
          matrixOp (unitModule.{u} G) (t • a) (t • b) (t • c) (t • d) := by
      simp only [matrixOp, map_smul, smul_add]
    have hp (f : Square →ᵇ ℂ) : planeHom.{u} G f = planeOp G f := rfl
    rw [rhoEntry_first.{u} G c s y x hc hs, rhoEntry_upper.{u} G c y x hc, rhoEntry_lower.{u} G c y x hc,
      rhoEntry_last.{u} G c s y x hc hs]
    simp only [map_sub, map_smul, map_add, map_one, map_star]
    simp only [hp]
    rw [rhoUnitProjection_apply, matrixOp_star, h1, hadd, matrixOp_sub, hsmul, hsmul,
      matrixOp_sub]
    simp only [star_add, star_one, smul_zero, sub_zero]
    congr 2
    abel_nf
  refine (congrArg (fieldHom (unitModule.{u} G).double) e).trans ?_
  exact (map_sub (fieldHom (unitModule.{u} G).double) _ _).trans
    (congrArg₂ (fun a b => a - b) (map_smul (fieldHom (unitModule.{u} G).double) c _)
      ((map_smul (fieldHom (unitModule.{u} G).double) (I * s) _).trans
        (congrArg (fun a => (I * s) • a) (map_one (fieldHom (unitModule.{u} G).double)))))

end Bost.Asymptotic

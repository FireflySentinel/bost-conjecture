module

public import Bost.Amenable.Asymptotic.RhoIdentity
public import Bost.Amenable.Asymptotic.SymbolLifts
public import Bost.Amenable.Asymptotic.OddKK
public import Bost.Amenable.Asymptotic.SymbolAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoSymbol1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance rhoSymbol2 : CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def rhoUnitProjection :
    openCube 1 →ᵇ (sumModule (unitModule.{u} G).module.hilbert
      (unitModule.{u} G).module.hilbert).adjointable :=
  rhoProjection (B := plane2.{u} G) (idCycle G) bottEntry

theorem planeSymbol_bottEntry (i j : Fin 2) (p : Square) :
    planeSymbolOf.{u} G (unitSectionHomTwo (bottEntry i j)) p =
      bottEntryValue i j (bottCoordinate p.1) (bottCoordinate p.2) :=
  bottEntry_apply i j p.1 p.2

theorem pointWeight_eq (p : Square) :
    pointWeight p = (1 + bottCoordinate p.1 ^ 2 + bottCoordinate p.2 ^ 2)⁻¹ := by
  have h : ‖squarePoint p‖ ^ 2 = bottCoordinate p.1 ^ 2 + bottCoordinate p.2 ^ 2 := by
    rw [Complex.sq_norm]
    simp [squarePoint, Complex.normSq_apply, sq]
  rw [pointWeight, h, add_assoc]

def rhoFieldSymbol (i j : Fin 2) (x : openCube 1) : Square →ᵇ ℂ :=
  (rhoWeight x : ℂ) • planeSymbolOf.{u} G (unitSectionHomTwo (bottEntry i j))

theorem rhoFieldSymbol_apply (i j : Fin 2) (x : openCube 1) (p : Square) :
    rhoFieldSymbol.{u} G i j x p = (rhoWeight x : ℂ) *
      (!![1, (bottCoordinate p.1 : ℂ) + bottCoordinate p.2 * I;
        (bottCoordinate p.1 : ℂ) - bottCoordinate p.2 * I, -1] i j * (pointWeight p : ℂ)) := by
  change (rhoWeight x : ℂ) * planeSymbolOf.{u} G (unitSectionHomTwo (bottEntry i j)) p = _
  rw [planeSymbol_bottEntry, bottEntryValue, div_eq_mul_inv, ← Complex.ofReal_inv,
    ← pointWeight_eq]

theorem rhoUnitProjection_apply (x : openCube 1) :
    rhoUnitProjection.{u} G x =
      matrixOp (unitModule.{u} G) (planeOp G (rhoFieldSymbol G 0 0 x))
        (planeOp G (rhoFieldSymbol G 0 1 x)) (planeOp G (rhoFieldSymbol G 1 0 x))
        (1 + planeOp G (rhoFieldSymbol G 1 1 x)) := by
  change matrixOp (idCycle.{u} G).target
    (rhoEntry (B := plane2.{u} G) (idCycle G) (bottEntry 0 0) x)
    (rhoEntry (B := plane2.{u} G) (idCycle G) (bottEntry 0 1) x)
    (rhoEntry (B := plane2.{u} G) (idCycle G) (bottEntry 1 0) x)
    (1 + rhoEntry (B := plane2.{u} G) (idCycle G) (bottEntry 1 1) x) = _
  rw [rhoEntry_idCycle, rhoEntry_idCycle, rhoEntry_idCycle, rhoEntry_idCycle]
  rfl

theorem rhoEntry_first (c s : ℂ) (y x : openCube 1) (hc : c = cubeCosine y.val)
    (hs : s = cubeSine y.val) :
    (quaternionBlock rhoAlpha rhoBeta 0 0) y x =
      c • (rhoFieldSymbol.{u} G 0 0 x + star (rhoFieldSymbol.{u} G 0 0 x) - 1) - (I * s) • 1 := by
  refine BoundedContinuousFunction.ext fun p => ?_
  change -star (rhoAlpha y x p) = c * (rhoFieldSymbol.{u} G 0 0 x p +
    star (rhoFieldSymbol.{u} G 0 0 x p) - 1) - I * s * 1
  rw [rhoAlpha_apply, rhoFieldSymbol_apply, hc, hs]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.empty_val', Complex.star_def, map_mul, map_sub,
    map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem rhoEntry_upper (c : ℂ) (y x : openCube 1) (hc : c = cubeCosine y.val) :
    (quaternionBlock rhoAlpha rhoBeta 0 1) y x =
      c • (rhoFieldSymbol.{u} G 0 1 x + star (rhoFieldSymbol.{u} G 1 0 x)) := by
  refine BoundedContinuousFunction.ext fun p => ?_
  change rhoBeta y x p = c * (rhoFieldSymbol.{u} G 0 1 x p +
    star (rhoFieldSymbol.{u} G 1 0 x p))
  rw [rhoBeta_apply, rhoFieldSymbol_apply, rhoFieldSymbol_apply, hc]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Complex.star_def, map_mul, map_sub,
    Complex.conj_ofReal, Complex.conj_I, squarePoint]
  ring

theorem rhoEntry_lower (c : ℂ) (y x : openCube 1) (hc : c = cubeCosine y.val) :
    (quaternionBlock rhoAlpha rhoBeta 1 0) y x =
      c • (rhoFieldSymbol.{u} G 1 0 x + star (rhoFieldSymbol.{u} G 0 1 x)) := by
  refine BoundedContinuousFunction.ext fun p => ?_
  change star (rhoBeta y x p) = c * (rhoFieldSymbol.{u} G 1 0 x p +
    star (rhoFieldSymbol.{u} G 0 1 x p))
  rw [rhoBeta_apply, rhoFieldSymbol_apply, rhoFieldSymbol_apply, hc]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Complex.star_def, map_mul, map_add,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, squarePoint]
  ring

theorem rhoEntry_last (c s : ℂ) (y x : openCube 1) (hc : c = cubeCosine y.val)
    (hs : s = cubeSine y.val) :
    (quaternionBlock rhoAlpha rhoBeta 1 1) y x =
      c • (rhoFieldSymbol.{u} G 1 1 x + star (rhoFieldSymbol.{u} G 1 1 x) + 1) - (I * s) • 1 := by
  refine BoundedContinuousFunction.ext fun p => ?_
  change rhoAlpha y x p = c * (rhoFieldSymbol.{u} G 1 1 x p +
    star (rhoFieldSymbol.{u} G 1 1 x p) + 1) - I * s * 1
  rw [rhoAlpha_apply, rhoFieldSymbol_apply, hc, hs]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Complex.star_def, map_mul,
    map_neg, map_one, Complex.conj_ofReal]
  ring

end Bost.Asymptotic

module

public import Bost.Amenable.Asymptotic.SymbolMatrix

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolMiddle1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance symbolMiddle2 :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def middleSize (P : Matrix (Fin 2) (Fin 2) SymbolRing) : ℝ :=
  ∑ k : Fin 2, ∑ l : Fin 2, ‖P k l‖

theorem norm_symbolSlice_le (P : Matrix (Fin 2) (Fin 2) SymbolRing) (y : openCube 1)
    (i j : Fin 2) : ‖symbolSlice y P i j‖ ≤ middleSize P :=
  ((P i j).norm_coe_le_norm y).trans (by
    unfold middleSize
    simp only [Fin.sum_univ_two]
    have h0 : 0 ≤ ‖P 0 0‖ := by positivity
    have h1 : 0 ≤ ‖P 0 1‖ := by positivity
    have h2 : 0 ≤ ‖P 1 0‖ := by positivity
    have h3 : 0 ≤ ‖P 1 1‖ := by positivity
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith)

def middleFamily (P : Matrix (Fin 2) (Fin 2) SymbolRing) :
    openCube 1 →ᵇ (innerModule.{u} G).module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => innerOp.{u} G (symbolSlice y P))
    (continuous_innerOp G _ fun i j => (P i j).continuous) (innerBound.{u} G (middleSize P))
    fun y => norm_innerOp_le G _ (norm_symbolSlice_le P y)

theorem middleFamily_apply (P : Matrix (Fin 2) (Fin 2) SymbolRing) (y : openCube 1) :
    middleFamily.{u} G P y = innerOp G (symbolSlice y P) := rfl

theorem middleFamily_mul (P Q : Matrix (Fin 2) (Fin 2) SymbolRing) :
    middleFamily.{u} G (P * Q) = middleFamily G P * middleFamily G Q :=
  BoundedContinuousFunction.ext fun y =>
    (congrArg (innerOp.{u} G) (symbolSlice_mul y P Q)).trans (innerOp_mul G _ _)

theorem middleFamily_add (P Q : Matrix (Fin 2) (Fin 2) SymbolRing) :
    middleFamily.{u} G (P + Q) = middleFamily G P + middleFamily G Q :=
  BoundedContinuousFunction.ext fun y =>
    (congrArg (innerOp.{u} G) (symbolSlice_add y P Q)).trans (innerOp_add G _ _)

theorem middleFamily_star (P : Matrix (Fin 2) (Fin 2) SymbolRing) :
    middleFamily.{u} G (star P) = star (middleFamily G P) :=
  BoundedContinuousFunction.ext fun y =>
    (congrArg (innerOp.{u} G) (symbolSlice_star y P)).trans (innerOp_star G _)

theorem middleFamily_one : middleFamily.{u} G 1 = 1 :=
  BoundedContinuousFunction.ext fun y =>
    (congrArg (innerOp.{u} G) (symbolSlice_one y)).trans (innerOp_one G)

end Bost.Asymptotic

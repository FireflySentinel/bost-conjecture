module

public import Bost.KK.Bott11.GeneratorProduct
public import Bost.Amenable.Asymptotic.WeightSymbols

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Bost.KK.Group Bost.KK.Suspension Bost.Amenable.HigsonKasparov.OddSuspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance generatorValuesFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance generatorValuesFact' : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

local instance generatorValuesAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def symbolValue (W : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2) (p : Square) : ℂ :=
  squareValue G (symbolCell G W t x i k) p

def bigValue (b : BigB.{u} G) (t x : openCube 1) (p : Square) : ℂ :=
  squareValue G ((show C₀(openCube 1, C₀(openCube 1, PlaneB.{u} G)) from b) t x) p

theorem bigValue_ext {b c : BigB.{u} G} (h : ∀ t x p, bigValue G b t x p = bigValue G c t x p) :
    b = c :=
  ZeroAtInftyContinuousMap.ext fun t => ZeroAtInftyContinuousMap.ext fun x =>
    squareValue_ext G (h t x)

theorem symbolValue_ext {W W' : SymbolSpace.{u} G}
    (h : ∀ t x i k p, symbolValue G W t x i k p = symbolValue G W' t x i k p) : W = W' := by
  refine ZeroAtInftyContinuousMap.ext fun t => SumSpace.ext ?_ ?_
  · refine ZeroAtInftyContinuousMap.ext fun x => SumSpace.ext ?_ ?_
    · exact squareValue_ext G (h t x 0 0)
    · exact squareValue_ext G (h t x 0 1)
  · refine ZeroAtInftyContinuousMap.ext fun x => SumSpace.ext ?_ ?_
    · exact squareValue_ext G (h t x 1 0)
    · exact squareValue_ext G (h t x 1 1)

theorem symbolValue_add (W W' : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2) (p : Square) :
    symbolValue G (W + W') t x i k p = symbolValue G W t x i k p + symbolValue G W' t x i k p := by
  fin_cases i <;> fin_cases k <;> rfl

theorem symbolValue_sub (W W' : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2) (p : Square) :
    symbolValue G (W - W') t x i k p = symbolValue G W t x i k p - symbolValue G W' t x i k p := by
  fin_cases i <;> fin_cases k <;> rfl

theorem symbolValue_operator
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing))
    (W : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2) (p : Square) :
    symbolValue G ((symbolOperator G M).val W) t x i k p =
      ∑ j : Fin 2, ∑ l : Fin 2, M i j k l t x p * symbolValue G W t x j l p := by
  unfold symbolValue
  rw [symbolCell_symbolOperator]
  simp only [Fin.sum_univ_two]
  rfl

theorem symbol_inner_value (W W' : SymbolSpace.{u} G) (t x : openCube 1) (p : Square) :
    bigValue G ((outerModule.{u} G).module.hilbert.inner W W') t x p =
      ∑ i : Fin 2, ∑ k : Fin 2, star (symbolValue G W t x i k p) * symbolValue G W' t x i k p := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem doubleSymbol_value (p : Square) :
    (wSymbol squareDouble).toFun p = star (pointPhaseSymbol p) := by
  change star ((Real.sqrt (radial (bottCoordinate p.1, bottCoordinate p.2)) : ℂ) *
    coordinate (bottCoordinate p.1, bottCoordinate p.2)) =
      star ((Real.sqrt (pointWeight p) : ℂ) * squarePoint p)
  have h₁ : radial (bottCoordinate p.1, bottCoordinate p.2) = pointWeight p := by
    have h : ‖squarePoint p‖ ^ 2 = bottCoordinate p.1 ^ 2 + bottCoordinate p.2 ^ 2 := by
      rw [Complex.sq_norm]
      simp [squarePoint, Complex.normSq_apply, sq]
    rw [radial, pointWeight, h, add_assoc]
  rw [h₁]
  rfl

theorem symbolValue_full (a b : SymbolRing) (W : SymbolSpace.{u} G) (t x : openCube 1)
    (i k : Fin 2) (p : Square) :
    symbolValue G ((symbolFullOp G a b).val W) t x i k p =
      ![![-(a t x p) * symbolValue G W t x 1 0 p + b t x p * symbolValue G W t x 1 1 p,
          star (b t x p) * symbolValue G W t x 1 0 p +
            star (a t x p) * symbolValue G W t x 1 1 p],
        ![-star (a t x p) * symbolValue G W t x 0 0 p + b t x p * symbolValue G W t x 0 1 p,
          star (b t x p) * symbolValue G W t x 0 0 p + a t x p * symbolValue G W t x 0 1 p]] i k := by
  rw [symbolFullOp, symbolValue_operator, quaternionFull, star_quaternionBlock, quaternionBlock]
  generalize symbolValue G W t x = V
  simp only [Fin.sum_univ_two]
  fin_cases i <;> fin_cases k
  · change 0 * V 0 0 p + 0 * V 0 1 p + (-(a t x p) * V 1 0 p + b t x p * V 1 1 p) =
      -(a t x p) * V 1 0 p + b t x p * V 1 1 p
    ring
  · change 0 * V 0 0 p + 0 * V 0 1 p + (star (b t x p) * V 1 0 p + star (a t x p) * V 1 1 p) =
      star (b t x p) * V 1 0 p + star (a t x p) * V 1 1 p
    ring
  · change -star (a t x p) * V 0 0 p + b t x p * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) =
      -star (a t x p) * V 0 0 p + b t x p * V 0 1 p
    ring
  · change star (b t x p) * V 0 0 p + a t x p * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) =
      star (b t x p) * V 0 0 p + a t x p * V 0 1 p
    ring

theorem symbolValue_grade (W : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2) (p : Square) :
    symbolValue G ((symbolGradeOp G).val W) t x i k p =
      ![(1 : ℂ), -1] i * symbolValue G W t x i k p := by
  rw [symbolGradeOp, symbolValue_operator]
  generalize symbolValue G W t x = V
  simp only [Fin.sum_univ_two]
  fin_cases i <;> fin_cases k
  · change 1 * V 0 0 p + 0 * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) = 1 * V 0 0 p
    ring
  · change 0 * V 0 0 p + 1 * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) = 1 * V 0 1 p
    ring
  · change 0 * V 0 0 p + 0 * V 0 1 p + (-1 * V 1 0 p + -0 * V 1 1 p) = -1 * V 1 0 p
    ring
  · change 0 * V 0 0 p + 0 * V 0 1 p + (-0 * V 1 0 p + -1 * V 1 1 p) = -1 * V 1 1 p
    ring

variable [IsTopologicalGroup G]

def tripleValue (η : TripleSpace.{u} G) (t x : openCube 1) (j : Fin 2) (p : Square) : ℂ :=
  squareValue G (tripleCell G η t x j) p

theorem symbolValue_mapZero (η : TripleSpace.{u} G) (t x : openCube 1) (i k : Fin 2)
    (p : Square) :
    symbolValue G (mapZero G η) t x i k p =
      ![![tripleValue G η t x 0 p, 0], ![0, tripleValue G η t x 1 p]] i k := by
  unfold symbolValue
  rw [symbolCell_mapZero]
  fin_cases i <;> fin_cases k <;> rfl

theorem symbolValue_mapOne (η : TripleSpace.{u} G) (t x : openCube 1) (i k : Fin 2)
    (p : Square) :
    symbolValue G (mapOne G η) t x i k p =
      ![![0, -tripleValue G η t x 1 p], ![tripleValue G η t x 0 p, 0]] i k := by
  unfold symbolValue
  rw [symbolCell_mapOne]
  fin_cases i <;> fin_cases k <;> rfl

theorem tripleValue_rep (f : PlaneB.{u} G) (η : TripleSpace.{u} G) (t x : openCube 1)
    (j : Fin 2) (p : Square) :
    tripleValue G (tripleRep G f η) t x j p = squareValue G f (t, x) * tripleValue G η t x j p := by
  unfold tripleValue
  rw [tripleRep_apply, tripleCell_representation]
  rfl

def coordLeft : (intervalCycle.{u} G).E.hilbert.V →L[ℂ] PlaneB.{u} G :=
  sumFst (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert

def coordRight : (intervalCycle.{u} G).E.hilbert.V →L[ℂ] PlaneB.{u} G :=
  sumSnd (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert

def productT : (intervalCycle.{u} G).E.hilbert.V →L[ℂ]
    (TripleSpace.{u} G →L[ℂ] SymbolSpace.{u} G) :=
  ((compL ℂ (TripleSpace.{u} G) (TripleSpace.{u} G) (SymbolSpace.{u} G) (mapZero G)).comp
      ((tripleRep G).comp (coordLeft G)) :) +
    ((compL ℂ (TripleSpace.{u} G) (TripleSpace.{u} G) (SymbolSpace.{u} G) (mapOne G)).comp
      ((tripleRep G).comp (coordRight G)) :)

theorem productT_apply (e : (intervalCycle.{u} G).E.hilbert.V) (η : TripleSpace.{u} G) :
    productT G e η = mapZero G (tripleRep G (coordLeft G e) η) +
      mapOne G (tripleRep G (coordRight G e) η) := rfl

theorem symbolValue_productT (e : (intervalCycle.{u} G).E.hilbert.V) (η : TripleSpace.{u} G)
    (t x : openCube 1) (i k : Fin 2) (p : Square) :
    symbolValue G (productT G e η) t x i k p =
      ![![squareValue G (coordLeft G e) (t, x) * tripleValue G η t x 0 p,
          -(squareValue G (coordRight G e) (t, x) * tripleValue G η t x 1 p)],
        ![squareValue G (coordRight G e) (t, x) * tripleValue G η t x 0 p,
          squareValue G (coordLeft G e) (t, x) * tripleValue G η t x 1 p]] i k := by
  rw [productT_apply, symbolValue_add, symbolValue_mapZero, symbolValue_mapOne]
  simp only [tripleValue_rep]
  fin_cases i <;> fin_cases k <;> simp

theorem triple_inner_value (η η' : TripleSpace.{u} G) (t x : openCube 1) (p : Square) :
    bigValue G ((tripleCycle.{u} G).E.hilbert.inner η η') t x p =
      ∑ j : Fin 2, star (tripleValue G η t x j p) * tripleValue G η' t x j p := by
  rw [Fin.sum_univ_two]
  rfl

theorem triple_right_value (g : BigB.{u} G) (η : TripleSpace.{u} G) (t x : openCube 1)
    (j : Fin 2) (p : Square) :
    tripleValue G ((tripleCycle.{u} G).E.hilbert.right g η) t x j p =
      tripleValue G η t x j p * bigValue G g t x p := by
  fin_cases j <;> rfl

theorem tripleValue_operator_zero (η : TripleSpace.{u} G) (t x : openCube 1) (p : Square) :
    tripleValue G ((tripleCycle.{u} G).operator.val η) t x 0 p =
      pointPhaseSymbol p * tripleValue G η t x 1 p := by
  change squareValue G ((star (symbolOp.{u} G (wSymbol squareDouble))).val
    (tripleCell G η t x 1)) p = _
  rw [symbolOp_star]
  change star ((wSymbol squareDouble).toFun p) * tripleValue G η t x 1 p = _
  rw [doubleSymbol_value, star_star]

theorem tripleValue_operator_one (η : TripleSpace.{u} G) (t x : openCube 1) (p : Square) :
    tripleValue G ((tripleCycle.{u} G).operator.val η) t x 1 p =
      star (pointPhaseSymbol p) * tripleValue G η t x 0 p := by
  change (wSymbol squareDouble).toFun p * tripleValue G η t x 0 p = _
  rw [doubleSymbol_value]

theorem intervalCycle_operator_left (e : (intervalCycle.{u} G).E.hilbert.V) (w : Square) :
    squareValue G (coordLeft G ((intervalCycle.{u} G).operator.val e)) w =
      star (intervalSymbol.toFun w) * squareValue G (coordRight G e) w := by
  change squareValue G ((star (symbolOp.{u} G intervalSymbol)).val (coordRight G e)) w = _
  rw [symbolOp_star]
  rfl

theorem intervalCycle_operator_right (e : (intervalCycle.{u} G).E.hilbert.V) (w : Square) :
    squareValue G (coordRight G ((intervalCycle.{u} G).operator.val e)) w =
      intervalSymbol.toFun w * squareValue G (coordLeft G e) w := rfl

end Bost.KK.Bott11

module

public import Bost.Amenable.Asymptotic.SymbolExpand
public import Bost.KK.BottProductSections

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance productModel1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

abbrev doubleModule : HilbertObj (plane2.{u} G) := (unitModule.{u} G).double

abbrev factorModule : HilbertObj (plane2.{u} G).susp.susp := (doubleModule.{u} G).suspension.suspension

def planePart (z : (doubleModule.{u} G).module.hilbert.V) (j : Fin 2) : PlaneB.{u} G :=
  ![z.1, z.2] j

def firstValue (η : (doubleModule.{u} G).module.hilbert.V) (j : Fin 2) (q : Square) : ℂ :=
  squareValue G (planePart G η j) q

def factorElement (ζ : (factorModule.{u} G).module.hilbert.V) (w : Square) :
    (doubleModule.{u} G).module.hilbert.V :=
  (show C₀(openCube 1, C₀(openCube 1, (doubleModule.{u} G).module.hilbert.V)) from ζ) w.1 w.2

def factorValue (ζ : (factorModule.{u} G).module.hilbert.V) (w : Square) (j : Fin 2)
    (p : Square) : ℂ :=
  squareValue G (planePart G (factorElement G ζ w) j) p

def blockElement (e : (outerModule.{u} G).module.hilbert.V) (w : Square) (s : Fin 2) :
    (doubleModule.{u} G).module.hilbert.V :=
  (show C₀(openCube 1, (doubleModule.{u} G).module.hilbert.V) from
    ![((show C₀(openCube 1, (innerModule.{u} G).double.module.hilbert.V) from e) w.1).1,
      ((show C₀(openCube 1, (innerModule.{u} G).double.module.hilbert.V) from e) w.1).2] s) w.2

def blockValue (e : (outerModule.{u} G).module.hilbert.V) (w : Square) (s j : Fin 2)
    (p : Square) : ℂ :=
  squareValue G (planePart G (blockElement G e w s) j) p

def coefficientValue (b : (plane2.{u} G).susp.susp.alg.carrier) (w p : Square) : ℂ :=
  squareValue G
    ((show C₀(openCube 1, C₀(openCube 1, PlaneB.{u} G)) from b) w.1 w.2) p

theorem planePart_ext {z z' : (doubleModule.{u} G).module.hilbert.V}
    (h : ∀ j, planePart G z j = planePart G z' j) : z = z' :=
  SumSpace.ext (h 0) (h 1)

theorem coefficient_ext {b c : (plane2.{u} G).susp.susp.alg.carrier}
    (h : ∀ w p, coefficientValue G b w p = coefficientValue G c w p) : b = c := by
  refine ZeroAtInftyContinuousMap.ext fun y1 => ZeroAtInftyContinuousMap.ext fun y2 =>
    squareValue_ext G fun p => ?_
  exact h (y1, y2) p

theorem factor_ext {ζ ζ' : (factorModule.{u} G).module.hilbert.V}
    (h : ∀ w j p, factorValue G ζ w j p = factorValue G ζ' w j p) : ζ = ζ' := by
  refine ZeroAtInftyContinuousMap.ext fun y1 => ZeroAtInftyContinuousMap.ext fun y2 =>
    planePart_ext G fun j => squareValue_ext G fun p => ?_
  exact h (y1, y2) j p

theorem block_ext {e e' : (outerModule.{u} G).module.hilbert.V}
    (h : ∀ w s j p, blockValue G e w s j p = blockValue G e' w s j p) : e = e' := by
  refine ZeroAtInftyContinuousMap.ext fun y1 => SumSpace.ext ?_ ?_
  · refine ZeroAtInftyContinuousMap.ext fun y2 => planePart_ext G fun j =>
      squareValue_ext G fun p => ?_
    exact h (y1, y2) 0 j p
  · refine ZeroAtInftyContinuousMap.ext fun y2 => planePart_ext G fun j =>
      squareValue_ext G fun p => ?_
    exact h (y1, y2) 1 j p

theorem first_inner (η η' : (doubleModule.{u} G).module.hilbert.V) (q : Square) :
    squareValue G ((doubleModule.{u} G).module.hilbert.inner η η') q =
      ∑ j, star (firstValue G η j q) * firstValue G η' j q := by
  rw [Fin.sum_univ_two]
  rfl

theorem factor_inner (ζ ζ' : (factorModule.{u} G).module.hilbert.V) (w p : Square) :
    coefficientValue G ((factorModule.{u} G).module.hilbert.inner ζ ζ') w p =
      ∑ j, star (factorValue G ζ w j p) * factorValue G ζ' w j p := by
  rw [Fin.sum_univ_two]
  rfl

theorem block_inner (e e' : (outerModule.{u} G).module.hilbert.V) (w p : Square) :
    coefficientValue G ((outerModule.{u} G).module.hilbert.inner e e') w p =
      ∑ s, ∑ j, star (blockValue G e w s j p) * blockValue G e' w s j p := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem factor_right (b : (plane2.{u} G).susp.susp.alg.carrier)
    (ζ : (factorModule.{u} G).module.hilbert.V) (w : Square) (j : Fin 2) (p : Square) :
    factorValue G ((factorModule.{u} G).module.hilbert.right b ζ) w j p =
      factorValue G ζ w j p * coefficientValue G b w p := by
  fin_cases j <;> rfl

theorem block_right (b : (plane2.{u} G).susp.susp.alg.carrier)
    (e : (outerModule.{u} G).module.hilbert.V) (w : Square) (s j : Fin 2) (p : Square) :
    blockValue G ((outerModule.{u} G).module.hilbert.right b e) w s j p =
      blockValue G e w s j p * coefficientValue G b w p := by
  fin_cases s <;> fin_cases j <;> rfl

def pointMatrix (N : Matrix (Fin 2) (Fin 2) SymbolRing) (w : Square) :
    (doubleModule.{u} G).module.hilbert.adjointable :=
  matrixOp (unitModule.{u} G) (planeOp G ((N 0 0 w.1) w.2)) (planeOp G ((N 0 1 w.1) w.2))
    (planeOp G ((N 1 0 w.1) w.2)) (planeOp G ((N 1 1 w.1) w.2))

theorem point_matrix_value (N : Matrix (Fin 2) (Fin 2) SymbolRing) (w p : Square)
    (z : (doubleModule.{u} G).module.hilbert.V) (j : Fin 2) :
    squareValue G (planePart G ((pointMatrix G N w).val z) j) p =
      N j 0 w.1 w.2 p * squareValue G (planePart G z 0) p +
        N j 1 w.1 w.2 p * squareValue G (planePart G z 1) p := by
  rw [pointMatrix, matrixOp_apply]
  fin_cases j <;> rfl

theorem block_symbol (N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing))
    (e : (outerModule.{u} G).module.hilbert.V) (w : Square) (s j : Fin 2) (p : Square) :
    blockValue G ((symbolOperator.{u} G N).val e) w s j p =
      ∑ t, ∑ k, N s t j k w.1 w.2 p * blockValue G e w t k p := by
  have h : blockElement G ((symbolOperator.{u} G N).val e) w s =
      (pointMatrix G (N s 0) w).val (blockElement G e w 0) +
        (pointMatrix G (N s 1) w).val (blockElement G e w 1) := by
    have key := matrixOp_apply (innerModule.{u} G) (middleFamily G (N 0 0) w.1)
      (middleFamily G (N 0 1) w.1) (middleFamily G (N 1 0) w.1) (middleFamily G (N 1 1) w.1)
      ((show C₀(openCube 1, (innerModule.{u} G).double.module.hilbert.V) from e) w.1)
    fin_cases s
    · exact congrArg (fun z : SumSpace (innerModule.{u} G).module.hilbert
          (innerModule.{u} G).module.hilbert =>
        (show C₀(openCube 1, (doubleModule.{u} G).module.hilbert.V) from z.1) w.2) key
    · exact congrArg (fun z : SumSpace (innerModule.{u} G).module.hilbert
          (innerModule.{u} G).module.hilbert =>
        (show C₀(openCube 1, (doubleModule.{u} G).module.hilbert.V) from z.2) w.2) key
  have hadd (z z' : (doubleModule.{u} G).module.hilbert.V) :
      squareValue G (planePart G (z + z') j) p =
        squareValue G (planePart G z j) p + squareValue G (planePart G z' j) p := by
    fin_cases j <;> rfl
  rw [blockValue, h, hadd, point_matrix_value, point_matrix_value, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

end Bost.Asymptotic

module

public import Bost.KK.Bott11.GeneratorSuspension
public import Bost.Amenable.Asymptotic.SymbolCycle
public import Bost.Amenable.Asymptotic.SymbolLifts
public import Bost.Amenable.Asymptotic.OddProductScalar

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

local instance generatorProductFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance generatorProductFact' : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

local instance generatorProductAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def squareDouble : Square ≃ₜ ℝ × ℝ := cubeHomeo.prodCongr cubeHomeo

theorem middleFamily_value (P : Matrix (Fin 2) (Fin 2) SymbolRing) (t x : openCube 1)
    (v : (innerModule.{u} G).module.hilbert.V) :
    (show C₀(openCube 1, (sumModule (unitModule.{u} G).module.hilbert
          (unitModule.{u} G).module.hilbert).V) from (middleFamily G P t).val v) x =
      sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert
        ((planeOp G (P 0 0 t x)).val ((show C₀(openCube 1, (sumModule
            (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V) from v) x).1 +
          (planeOp G (P 0 1 t x)).val ((show C₀(openCube 1, (sumModule
            (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V) from v) x).2)
        ((planeOp G (P 1 0 t x)).val ((show C₀(openCube 1, (sumModule
            (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V) from v) x).1 +
          (planeOp G (P 1 1 t x)).val ((show C₀(openCube 1, (sumModule
            (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V) from v) x).2) :=
  matrixOp_apply (unitModule.{u} G) (planeOp G (P 0 0 t x)) (planeOp G (P 0 1 t x))
    (planeOp G (P 1 0 t x)) (planeOp G (P 1 1 t x)) _

theorem symbolOperator_value
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) (t : openCube 1)
    (W : (outerModule.{u} G).module.hilbert.V) :
    (show C₀(openCube 1, (sumModule (innerModule.{u} G).module.hilbert
          (innerModule.{u} G).module.hilbert).V) from (symbolOperator G M).val W) t =
      sumMk (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert
        ((middleFamily G (M 0 0) t).val ((show C₀(openCube 1, (sumModule
            (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from W) t).1 +
          (middleFamily G (M 0 1) t).val ((show C₀(openCube 1, (sumModule
            (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from W) t).2)
        ((middleFamily G (M 1 0) t).val ((show C₀(openCube 1, (sumModule
            (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from W) t).1 +
          (middleFamily G (M 1 1) t).val ((show C₀(openCube 1, (sumModule
            (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V) from W) t).2) :=
  matrixOp_apply (innerModule.{u} G) (middleFamily G (M 0 0) t) (middleFamily G (M 0 1) t)
    (middleFamily G (M 1 0) t) (middleFamily G (M 1 1) t) _

def pairAt (v : (innerModule.{u} G).module.hilbert.V) (x : openCube 1) (k : Fin 2) :
    PlaneB.{u} G :=
  let u := (show C₀(openCube 1, (sumModule (unitModule.{u} G).module.hilbert
    (unitModule.{u} G).module.hilbert).V) from v) x
  ![u.1, u.2] k

theorem pairAt_add (v w : (innerModule.{u} G).module.hilbert.V) (x : openCube 1) (k : Fin 2) :
    pairAt G (v + w) x k = pairAt G v x k + pairAt G w x k := by
  fin_cases k <;> rfl

theorem pairAt_middleFamily (P : Matrix (Fin 2) (Fin 2) SymbolRing) (t x : openCube 1)
    (v : (innerModule.{u} G).module.hilbert.V) (k : Fin 2) :
    pairAt G ((middleFamily G P t).val v) x k =
      (planeOp G (P k 0 t x)).val (pairAt G v x 0) +
        (planeOp G (P k 1 t x)).val (pairAt G v x 1) := by
  have h := middleFamily_value G P t x v
  unfold pairAt
  rw [h]
  fin_cases k <;> rfl

def symbolCell (W : (outerModule.{u} G).module.hilbert.V) (t x : openCube 1) (i k : Fin 2) :
    PlaneB.{u} G :=
  let V := (show C₀(openCube 1, (sumModule (innerModule.{u} G).module.hilbert
    (innerModule.{u} G).module.hilbert).V) from W) t
  pairAt G (![V.1, V.2] i) x k

theorem symbolCell_symbolOperator
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing))
    (W : (outerModule.{u} G).module.hilbert.V) (t x : openCube 1) (i k : Fin 2) :
    symbolCell G ((symbolOperator G M).val W) t x i k =
      ∑ j : Fin 2, ∑ l : Fin 2,
        (planeOp G (M i j k l t x)).val (symbolCell G W t x j l) := by
  have h := symbolOperator_value G M t W
  have e : symbolCell G ((symbolOperator G M).val W) t x i k =
      pairAt G ((middleFamily G (M i 0) t).val (![((show C₀(openCube 1,
          (sumModule (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V)
            from W) t).1, ((show C₀(openCube 1, (sumModule (innerModule.{u} G).module.hilbert
              (innerModule.{u} G).module.hilbert).V) from W) t).2] 0)) x k +
        pairAt G ((middleFamily G (M i 1) t).val (![((show C₀(openCube 1,
          (sumModule (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V)
            from W) t).1, ((show C₀(openCube 1, (sumModule (innerModule.{u} G).module.hilbert
              (innerModule.{u} G).module.hilbert).V) from W) t).2] 1)) x k := by
    rw [← pairAt_add]
    unfold symbolCell
    rw [h]
    fin_cases i <;> rfl
  rw [e, pairAt_middleFamily, pairAt_middleFamily, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_symbolBott (Φ : Square ≃ₜ ℝ × ℝ) :
    IsIso (evenClass (symbolClass.{u} G (wSymbol Φ) (wSymbol_unimodular Φ))) := by
  change IsIso (cls (fredholmCycle.{u} G Φ))
  rw [← fredholm_class]
  have h₁ : IsIso (ofHom (unitComplexHom.{u} G)) := (unitComplexIso G).isIso_hom
  have h₂ := isIso_complexBott.{u} G
  have h₃ : IsIso (ofHom (kappaMap.{u} G Φ)) :=
    (KKCone.isoOfBijective (kappaMap G Φ) (kappaMap_bijective G Φ)).isIso_hom
  infer_instance

theorem isIso_susp_susp_symbolBott (Φ : Square ≃ₜ ℝ × ℝ) :
    IsIso (suspClasses (suspClasses
      (evenClass (symbolClass.{u} G (wSymbol Φ) (wSymbol_unimodular Φ))))) := by
  have h := isIso_symbolBott.{u} G Φ
  exact inferInstanceAs (IsIso (suspension.map (suspension.map
    (evenClass (symbolClass.{u} G (wSymbol Φ) (wSymbol_unimodular Φ))))))

end Bost.KK.Bott11

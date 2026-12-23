module

public import Bost.KK.Bott11.GeneratorProductValues
public import Bost.Amenable.Asymptotic.ProductPair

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

local instance generatorPositiveFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance generatorPositiveFact' : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

local instance generatorPositiveAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def rootElement : PlaneB.{u} G :=
  ofSquare G
    ⟨⟨fun p => (Real.sqrt (pointWeight p) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_pointWeight)⟩, by
      have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_pointWeight
      rw [Real.sqrt_zero] at h
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      rwa [Complex.ofReal_zero] at h'⟩

def rootCLM : (cplxUnit.{u} G).alg.carrier →L[ℂ] PlaneB.{u} G :=
  LinearMap.mkContinuous
    { toFun := fun c => downValue G c • rootElement G
      map_add' := fun a b => add_smul (downValue G a) (downValue G b) (rootElement G)
      map_smul' := fun r a => mul_smul r (downValue G a) (rootElement G) } ‖rootElement.{u} G‖
    (fun c => by
      change ‖downValue G c • rootElement G‖ ≤ _
      rw [norm_smul, mul_comm]
      exact le_of_eq rfl)

def rootLift (f : PlaneB.{u} G) : BigB.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ) (constField (Y := openCube 1) (𝕜 := ℂ) (rootCLM G))
    (show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from f)

theorem rootLift_value (f : PlaneB.{u} G) (t x : openCube 1) (p : Square) :
    bigValue G (rootLift G f) t x p =
      squareValue G f (t, x) * (Real.sqrt (pointWeight p) : ℂ) := rfl

theorem productFirst_interval (t x : openCube 1) (p : Square) :
    productFirst t x p =
      -((Real.sqrt (pointWeight p) : ℂ) * star (intervalSymbol.toFun (t, x))) := by
  rw [productFirst_apply, intervalFirst_apply]
  change _ = -((Real.sqrt (pointWeight p) : ℂ) * star ((cubeCosine t.val : ℂ) *
    (2 * (rhoWeight x : ℂ) - 1) - (cubeSine t.val : ℂ) * I))
  simp only [Complex.star_def, map_sub, map_mul, conj_ofReal, conj_I, map_one, map_ofNat]
  ring

def liftMatrix : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing) :=
  !![0, !![-intervalFirst, 0; 0, star intervalFirst];
    !![-star intervalFirst, 0; 0, intervalFirst], 0]

theorem symbolValue_liftMatrix (W : SymbolSpace.{u} G) (t x : openCube 1) (i k : Fin 2)
    (p : Square) :
    symbolValue G ((symbolOperator G liftMatrix).val W) t x i k p =
      ![![-(intervalFirst t x p) * symbolValue G W t x 1 0 p,
          star (intervalFirst t x p) * symbolValue G W t x 1 1 p],
        ![-star (intervalFirst t x p) * symbolValue G W t x 0 0 p,
          intervalFirst t x p * symbolValue G W t x 0 1 p]] i k := by
  rw [symbolValue_operator, liftMatrix]
  generalize symbolValue G W t x = V
  simp only [Fin.sum_univ_two]
  fin_cases i <;> fin_cases k
  · change 0 * V 0 0 p + 0 * V 0 1 p + (-(intervalFirst t x p) * V 1 0 p + 0 * V 1 1 p) =
      -(intervalFirst t x p) * V 1 0 p
    ring
  · change 0 * V 0 0 p + 0 * V 0 1 p + (0 * V 1 0 p + star (intervalFirst t x p) * V 1 1 p) =
      star (intervalFirst t x p) * V 1 1 p
    ring
  · change -star (intervalFirst t x p) * V 0 0 p + 0 * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) =
      -star (intervalFirst t x p) * V 0 0 p
    ring
  · change 0 * V 0 0 p + intervalFirst t x p * V 0 1 p + (0 * V 1 0 p + 0 * V 1 1 p) =
      intervalFirst t x p * V 0 1 p
    ring

def doubleRootSymbol : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_pointWeight)))) 2 fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h : Real.sqrt (pointWeight p) ≤ 1 := Real.sqrt_le_one.mpr (pointWeight_le_one p)
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩

theorem liftMatrix_anticommutator :
    liftMatrix * quaternionFull productFirst productSecond +
        quaternionFull productFirst productSecond * liftMatrix =
      star (scalarBlocks (liftPoint doubleRootSymbol * intervalFirst)) *
        scalarBlocks (liftPoint doubleRootSymbol * intervalFirst) := by
  have key {R : Type} [CommRing R] [StarRing R] (u b m r : R) (hm : star m = m)
      (hr : star r * r = 2 * m * (star u * u)) :
      !![0, !![-u, 0; 0, star u]; !![-star u, 0; 0, u], 0] * quaternionFull (m * u) b +
          quaternionFull (m * u) b * !![0, !![-u, 0; 0, star u]; !![-star u, 0; 0, u], 0] =
        star (scalarBlocks r) * scalarBlocks r := by
    have hs : star (scalarBlocks r) = scalarBlocks (star r) := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.star_apply]
      refine Matrix.ext fun k l => ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [scalarBlocks]
    rw [hs, quaternionFull, star_quaternionBlock, quaternionBlock]
    refine Matrix.ext fun i j => ?_
    refine Matrix.ext fun k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [scalarBlocks, Matrix.mul_apply, Fin.sum_univ_two, hm, hr] <;> ring
  have hm : star (liftPoint pointRootSymbol) = liftPoint pointRootSymbol := by
    refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
      BoundedContinuousFunction.ext fun p => ?_
    exact Complex.conj_ofReal (Real.sqrt (pointWeight p))
  have hr : star (liftPoint doubleRootSymbol * intervalFirst) *
        (liftPoint doubleRootSymbol * intervalFirst) =
      2 * liftPoint pointRootSymbol * (star intervalFirst * intervalFirst) := by
    refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
      BoundedContinuousFunction.ext fun p => ?_
    change star ((Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) * intervalFirst y x p) *
        ((Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) * intervalFirst y x p) =
      2 * (Real.sqrt (pointWeight p) : ℂ) * (star (intervalFirst y x p) * intervalFirst y x p)
    have h : (Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) *
        (Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) =
        2 * (Real.sqrt (pointWeight p) : ℂ) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg zero_le_two (Real.sqrt_nonneg _)), Complex.ofReal_mul,
        Complex.ofReal_ofNat]
    have h' : star (Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) =
        (Real.sqrt (2 * Real.sqrt (pointWeight p)) : ℂ) := Complex.conj_ofReal _
    rw [star_mul', h', ← h]
    ring
  exact key intervalFirst productSecond (liftPoint pointRootSymbol) _ hm hr

theorem lift_positive (a : (cplxUnit.{u} G).alg.carrier) :
    KasparovCycle.IsPositiveOperator (M := (outerModule.{u} G).module.hilbert)
      ((symbolScalar G a).val *
          ((symbolOperator G liftMatrix).val *
              (symbolFullOp G productFirst productSecond).val +
            (symbolFullOp G productFirst productSecond).val *
              (symbolOperator G liftMatrix).val) * (symbolScalar G (star a)).val) := by
  let R := symbolOperator.{u} G (scalarBlocks (liftPoint doubleRootSymbol * intervalFirst))
  let Q := R * symbolScalar G (star a)
  have hsum : symbolOperator.{u} G liftMatrix * symbolFullOp G productFirst productSecond +
      symbolFullOp G productFirst productSecond * symbolOperator G liftMatrix = star R * R := by
    change _ = star (symbolOperator G _) * symbolOperator G _
    rw [← symbolOperator_star, ← symbolOperator_mul]
    unfold symbolFullOp
    rw [← symbolOperator_mul, ← symbolOperator_mul, ← symbolOperator_add,
      liftMatrix_anticommutator]
  have h : symbolScalar G a * (star R * R) * symbolScalar G (star a) = star Q * Q := by
    have e : star (symbolScalar G (star a)) = symbolScalar.{u} G a := by
      rw [← map_star, star_star]
    change _ = star (R * symbolScalar G (star a)) * (R * symbolScalar G (star a))
    rw [star_mul, e]
    simp only [mul_assoc]
  have h' : (symbolScalar G a).val *
      ((symbolOperator G liftMatrix).val * (symbolFullOp G productFirst productSecond).val +
        (symbolFullOp G productFirst productSecond).val * (symbolOperator G liftMatrix).val) *
      (symbolScalar G (star a)).val = (star Q * Q).val := by
    rw [← h, ← hsum]
    rfl
  rw [h']
  intro v
  obtain ⟨c, hc⟩ := (outerModule.{u} G).module.hilbert.inner_positive (Q.val v)
  refine ⟨c, ?_⟩
  have e : (outerModule.{u} G).module.hilbert.inner v ((star Q * Q).val v) =
      (outerModule.{u} G).module.hilbert.inner (Q.val v) (Q.val v) :=
    ((outerModule.{u} G).module.hilbert.isAdjoint_star Q v (Q.val v)).symm
  rw [e]
  exact hc

end Bost.KK.Bott11

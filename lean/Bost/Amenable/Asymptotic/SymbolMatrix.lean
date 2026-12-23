module

public import Bost.Amenable.Asymptotic.PlaneMultiplier
public import Bost.Amenable.Asymptotic.Lemma75Matrix
public import Bost.Amenable.Asymptotic.Radius

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

abbrev PlaneSymbol := openCube 1 →ᵇ (Square →ᵇ ℂ)

abbrev SymbolRing := openCube 1 →ᵇ PlaneSymbol

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolMatrixFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance symbolMatrixAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

abbrev innerModule : HilbertObj (plane2.{u} G).susp := (unitModule.{u} G).double.suspension

abbrev outerModule : HilbertObj (plane2.{u} G).susp.susp := (innerModule.{u} G).double.suspension

def planeL : (Square →ᵇ ℂ) →L[ℂ] (unitModule.{u} G).module.hilbert.adjointable :=
  (planeHom.{u} G).toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (planeHom.{u} G) f

def planeFamily (f : PlaneSymbol) :
    openCube 1 →ᵇ (unitModule.{u} G).module.hilbert.adjointable :=
  (planeL.{u} G).compLeftContinuousBounded (openCube 1) f

theorem planeFamily_apply (f : PlaneSymbol) (x : openCube 1) :
    planeFamily.{u} G f x = planeOp G (f x) := rfl

theorem planeFamily_add (f g : PlaneSymbol) :
    planeFamily.{u} G (f + g) = planeFamily G f + planeFamily G g :=
  BoundedContinuousFunction.ext fun x => map_add (planeHom.{u} G) (f x) (g x)

theorem planeFamily_sub (f g : PlaneSymbol) :
    planeFamily.{u} G (f - g) = planeFamily G f - planeFamily G g :=
  BoundedContinuousFunction.ext fun x => map_sub (planeHom.{u} G) (f x) (g x)

theorem planeFamily_mul (f g : PlaneSymbol) :
    planeFamily.{u} G (f * g) = planeFamily G f * planeFamily G g :=
  BoundedContinuousFunction.ext fun x => map_mul (planeHom.{u} G) (f x) (g x)

theorem planeFamily_star (f : PlaneSymbol) :
    planeFamily.{u} G (star f) = star (planeFamily G f) :=
  BoundedContinuousFunction.ext fun x => map_star (planeHom.{u} G) (f x)

theorem planeFamily_one : planeFamily.{u} G 1 = 1 :=
  BoundedContinuousFunction.ext fun _ => map_one (planeHom.{u} G)

theorem planeFamily_zero : planeFamily.{u} G 0 = 0 :=
  BoundedContinuousFunction.ext fun _ => map_zero (planeHom.{u} G)

theorem continuous_fieldHom_norm {B : Obj.{u} ℂ G} (E : HilbertObj B)
    (w : openCube 1 →ᵇ E.module.hilbert.adjointable) : ‖fieldHom E w‖ ≤ ‖w‖ := by
  have : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩
  let : CStarAlgebra E.module.hilbert.adjointable :=
    HilbertModule.complexAdjointable E.module.hilbert
  let : CStarAlgebra E.suspension.module.hilbert.adjointable :=
    HilbertModule.complexAdjointable E.suspension.module.hilbert
  exact NonUnitalStarAlgHom.norm_apply_le (fieldHom E) w

def innerOp (N : Matrix (Fin 2) (Fin 2) PlaneSymbol) :
    (innerModule.{u} G).module.hilbert.adjointable :=
  fieldHom (unitModule.{u} G).double (matrixFamily (unitModule.{u} G)
    (planeFamily G (N 0 0)) (planeFamily G (N 0 1)) (planeFamily G (N 1 0))
    (planeFamily G (N 1 1)))

theorem innerOp_mul (N N' : Matrix (Fin 2) (Fin 2) PlaneSymbol) :
    innerOp.{u} G (N * N') = innerOp G N * innerOp G N' := by
  refine Eq.trans ?_ (map_mul (fieldHom (unitModule.{u} G).double) _ _)
  refine congrArg (fieldHom (unitModule.{u} G).double) ?_
  rw [matrixFamily_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, planeFamily_add, planeFamily_mul]

theorem innerOp_star (N : Matrix (Fin 2) (Fin 2) PlaneSymbol) :
    innerOp.{u} G (star N) = star (innerOp G N) := by
  refine Eq.trans ?_ (map_star (fieldHom (unitModule.{u} G).double) _)
  refine congrArg (fieldHom (unitModule.{u} G).double) ?_
  rw [matrixFamily_star]
  simp only [Matrix.star_apply, planeFamily_star]

theorem innerOp_add (N N' : Matrix (Fin 2) (Fin 2) PlaneSymbol) :
    innerOp.{u} G (N + N') = innerOp G N + innerOp G N' := by
  refine Eq.trans ?_ (map_add (fieldHom (unitModule.{u} G).double) _ _)
  refine congrArg (fieldHom (unitModule.{u} G).double) ?_
  refine BoundedContinuousFunction.ext fun x => ?_
  simp only [matrixFamily, Matrix.add_apply, planeFamily_add, map_add,
    BoundedContinuousFunction.add_apply]
  abel

theorem innerOp_one : innerOp.{u} G 1 = 1 := by
  refine Eq.trans ?_ (map_one (fieldHom (unitModule.{u} G).double))
  refine congrArg (fieldHom (unitModule.{u} G).double) ?_
  refine Eq.trans ?_ (matrixFamily_one (unitModule.{u} G))
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), planeFamily_one, planeFamily_zero]

theorem continuous_innerOp {X : Type*} [TopologicalSpace X]
    (N : X → Matrix (Fin 2) (Fin 2) PlaneSymbol) (h : ∀ i j, Continuous fun x => N x i j) :
    Continuous fun x => innerOp.{u} G (N x) := by
  have hp (i j : Fin 2) : Continuous fun x => planeFamily.{u} G (N x i j) :=
    ((planeL.{u} G).compLeftContinuousBounded (openCube 1)).continuous.comp (h i j)
  exact (continuous_fieldHom (unitModule.{u} G).double).comp
    (continuous_matrixFamily (unitModule.{u} G) (hp 0 0) (hp 0 1) (hp 1 0) (hp 1 1))

def innerBound (C : ℝ) : ℝ :=
  (‖cornerOne (unitModule.{u} G)‖ + ‖cornerTwo (unitModule.{u} G)‖ +
    ‖cornerThree (unitModule.{u} G)‖ + ‖cornerFour (unitModule.{u} G)‖) * (‖planeL.{u} G‖ * C)

theorem norm_innerOp_le (N : Matrix (Fin 2) (Fin 2) PlaneSymbol) {C : ℝ}
    (hC : ∀ i j, ‖N i j‖ ≤ C) : ‖innerOp.{u} G N‖ ≤ innerBound.{u} G C := by
  unfold innerBound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hp (i j : Fin 2) : ‖planeFamily.{u} G (N i j)‖ ≤ ‖planeL.{u} G‖ * C :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) hC0)).mpr fun x =>
      ((planeL.{u} G).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((N i j).norm_coe_le_norm x).trans (hC i j)) (norm_nonneg _))
  refine (continuous_fieldHom_norm G (unitModule.{u} G).double _).trans ?_
  have hQ : 0 ≤ ‖planeL.{u} G‖ * C := mul_nonneg (norm_nonneg _) hC0
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (add_nonneg (add_nonneg (add_nonneg
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) hQ)).mpr fun x => ?_
  have hc (L : (unitModule.{u} G).module.hilbert.adjointable →L[ℂ]
      (sumModule (unitModule.{u} G).module.hilbert
        (unitModule.{u} G).module.hilbert).adjointable) (i j : Fin 2) :
      ‖L (planeFamily G (N i j) x)‖ ≤ ‖L‖ * (‖planeL.{u} G‖ * C) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((planeFamily G (N i j)).norm_coe_le_norm x).trans (hp i j)) (norm_nonneg _))
  rw [add_mul, add_mul, add_mul]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (hc _ 0 0) (hc _ 0 1))
    (hc _ 1 0)) (hc _ 1 1)

def symbolEval (y : openCube 1) : SymbolRing →+* PlaneSymbol where
  toFun f := f y
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def symbolSlice (y : openCube 1) (P : Matrix (Fin 2) (Fin 2) SymbolRing) :
    Matrix (Fin 2) (Fin 2) PlaneSymbol :=
  (symbolEval y).mapMatrix P

theorem symbolSlice_mul (y : openCube 1) (P Q : Matrix (Fin 2) (Fin 2) SymbolRing) :
    symbolSlice y (P * Q) = symbolSlice y P * symbolSlice y Q :=
  map_mul (symbolEval y).mapMatrix P Q

theorem symbolSlice_add (y : openCube 1) (P Q : Matrix (Fin 2) (Fin 2) SymbolRing) :
    symbolSlice y (P + Q) = symbolSlice y P + symbolSlice y Q :=
  map_add (symbolEval y).mapMatrix P Q

theorem symbolSlice_one (y : openCube 1) : symbolSlice y 1 = 1 :=
  map_one (symbolEval y).mapMatrix

theorem symbolSlice_star (y : openCube 1) (P : Matrix (Fin 2) (Fin 2) SymbolRing) :
    symbolSlice y (star P) = star (symbolSlice y P) :=
  Matrix.ext fun _ _ => rfl

end Bost.Asymptotic

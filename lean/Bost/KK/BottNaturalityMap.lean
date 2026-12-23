module

public import Bost.KK.BottCycle
public import Bost.KK.BottTensorCovariant

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.KK.BottCycle

open Analytic Statement Criterion.Universal BottTensor Suspension

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)


local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := Y.alg.carrier)
local notation "L" => EquivariantHilbertModule.hilbert (tensorModule X)
local notation "K" => EquivariantHilbertModule.hilbert (tensorModule Y)
local notation "J" => openCube 8

local instance bottNatSourceCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance bottNatTargetCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def tensorMap : (L).V →L[𝕜] (K).V := coeffMap H f.toHom f.norm_le

theorem tensorMap_tmul (v : H) (a : X.alg.carrier) :
    tensorMap f (HilbertTensor.tmul M H v a) = HilbertTensor.tmul N H v (f.toHom a) :=
  coeffMap_tmul H f.toHom f.norm_le v a

theorem tensorMap_rep (a : X.alg.carrier) (x : (L).V) :
    tensorMap f ((repBase X a).val x) = (repBase Y (f.toHom a)).val (tensorMap f x) := by
  have he : (tensorMap f).comp (repBase X a).val =
      (repBase Y (f.toHom a)).val.comp (tensorMap f) := by
    apply ext_tmul_to H
    intro v b
    change tensorMap f ((repBase X a).val (HilbertTensor.tmul M H v b)) =
      (repBase Y (f.toHom a)).val (tensorMap f (HilbertTensor.tmul M H v b))
    rw [repBase_tmul,tensorMap_tmul,tensorMap_tmul,repBase_tmul,map_mul]
  exact DFunLike.congr_fun he x

open scoped Matrix.Norms.L2Operator in
theorem tensorMap_matrix (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (x : (L).V) :
    tensorMap f ((matrixAmp X T).val x) = (matrixAmp Y T).val (tensorMap f x) := by
  have he : (tensorMap f).comp (matrixAmp X T).val =
      (matrixAmp Y T).val.comp (tensorMap f) := by
    apply ext_tmul_to H
    intro v b
    change tensorMap f ((matrixAmp X T).val (HilbertTensor.tmul M H v b)) =
      (matrixAmp Y T).val (tensorMap f (HilbertTensor.tmul M H v b))
    rw [matrixAmp_tmul,tensorMap_tmul,tensorMap_tmul,matrixAmp_tmul]
  exact DFunLike.congr_fun he x

theorem tensorMap_action (k : G) (x : (L).V) :
    tensorMap f ((tensorModule X).act k x) = (tensorModule Y).act k (tensorMap f x) := by
  have he : (tensorMap f).comp ((tensorModule X).act k).toLinearIsometry.toContinuousLinearMap =
      ((tensorModule Y).act k).toLinearIsometry.toContinuousLinearMap.comp (tensorMap f) := by
    apply ext_tmul_to H
    intro v b
    change tensorMap f ((tensorModule X).act k (HilbertTensor.tmul M H v b)) =
      (tensorModule Y).act k (tensorMap f (HilbertTensor.tmul M H v b))
    rw [tensor_act_tmul,tensorMap_tmul,tensorMap_tmul,tensor_act_tmul,f.equivariant]
  exact DFunLike.congr_fun he x

def sectionMap : (moduleE X).hilbert.V →L[𝕜] (moduleE Y).hilbert.V :=
  constField (Y := J) (tensorMap f)

def pushMap : (moduleE X).hilbert.V →L[𝕜]
    ((Y.suspN 8).alg.carrier →L[𝕜] (moduleE Y).hilbert.V) :=
  (moduleE Y).hilbert.right.flip.comp (sectionMap f)

theorem pushMap_apply (x : (moduleE X).hilbert.V) (b : (Y.suspN 8).alg.carrier) (t : J) :
    pushMap f x (show C₀(J,Y.alg.carrier) from b) t = (K).right ((show C₀(J,Y.alg.carrier) from b) t) (tensorMap f (x t)) := rfl

theorem pushMap_inner (x y : (moduleE X).hilbert.V) (b b' : (Y.suspN 8).alg.carrier) :
    (moduleE Y).hilbert.inner (pushMap f x b) (pushMap f y b') =
      star b * ((f.suspN 8).toHom ((moduleE X).hilbert.inner x y) * b') := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (K).inner (pushMap f x (show C₀(J,Y.alg.carrier) from b) t) (pushMap f y (show C₀(J,Y.alg.carrier) from b') t) =
    star ((show C₀(J,Y.alg.carrier) from b) t) * (f.toHom ((L).inner (x t) (y t)) * (show C₀(J,Y.alg.carrier) from b') t)
  rw [pushMap_apply,pushMap_apply,(K).inner_right_left,(K).inner_right,
    show (K).inner (tensorMap f (x t)) (tensorMap f (y t)) = f.toHom ((L).inner (x t) (y t)) from
      coeffMap_inner H f.toHom f.norm_le (x t) (y t)]

theorem pushMap_rep (a : X.alg.carrier) (x : (moduleE X).hilbert.V) (b : (Y.suspN 8).alg.carrier) :
    representation Y (f.toHom a) (pushMap f x b) = pushMap f (representation X a x) b := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (repBase Y (f.toHom a)).val (pushMap f x (show C₀(J,Y.alg.carrier) from b) t) =
    (K).right ((show C₀(J,Y.alg.carrier) from b) t) (tensorMap f ((repBase X a).val (x t)))
  rw [pushMap_apply,((K).isAdjoint_star (repBase Y (f.toHom a))).rightLinear,tensorMap_rep]

theorem pushMap_grading (x : (moduleE X).hilbert.V) (b : (Y.suspN 8).alg.carrier) :
    (grading Y).val (pushMap f x b) = pushMap f ((grading X).val x) b := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (matrixAmp Y (BottMatrix.parity 𝕜)).val (pushMap f x (show C₀(J,Y.alg.carrier) from b) t) =
    (K).right ((show C₀(J,Y.alg.carrier) from b) t) (tensorMap f ((matrixAmp X (BottMatrix.parity 𝕜)).val (x t)))
  rw [pushMap_apply,((K).isAdjoint_star (matrixAmp Y (BottMatrix.parity 𝕜))).rightLinear,tensorMap_matrix]

theorem pushMap_action (k : G) (x : (moduleE X).hilbert.V) (b : (Y.suspN 8).alg.carrier) :
    (moduleE Y).act k (pushMap f x b) = pushMap f ((moduleE X).act k x) ((Y.suspN 8).alg.action k b) := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule Y).act k (pushMap f x (show C₀(J,Y.alg.carrier) from b) t) =
    (K).right (Y.alg.action k ((show C₀(J,Y.alg.carrier) from b) t)) (tensorMap f ((tensorModule X).act k (x t)))
  rw [pushMap_apply,(tensorModule Y).act_right,tensorMap_action]

theorem pushMap_operator (x : (moduleE X).hilbert.V) (b : (Y.suspN 8).alg.carrier) :
    (operator Y).val (pushMap f x b) = pushMap f ((operator X).val x) b := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (opPoint Y t).val (pushMap f x (show C₀(J,Y.alg.carrier) from b) t) =
    (K).right ((show C₀(J,Y.alg.carrier) from b) t) (tensorMap f ((opPoint X t).val (x t)))
  rw [pushMap_apply,((K).isAdjoint_star (opPoint Y t)).rightLinear]
  change (K).right ((show C₀(J,Y.alg.carrier) from b) t) ((matrixAmp Y (BottRadial.cubeBounded 𝕜 t)).val (tensorMap f (x t))) =
    (K).right ((show C₀(J,Y.alg.carrier) from b) t) (tensorMap f ((matrixAmp X (BottRadial.cubeBounded 𝕜 t)).val (x t)))
  rw [tensorMap_matrix]

end Bost.KK.BottCycle

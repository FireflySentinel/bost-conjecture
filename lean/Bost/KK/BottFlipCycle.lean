module

public import Bost.KK.BottNaturality
public import Bost.KK.BottFlipTensor
public import Bost.KK.BottFlipCoefficient
public import Bost.KK.Gluing.CycleMap
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.KK.BottCycle

open Analytic Statement Criterion.Universal Suspension BottTensor BottCube

universe u v


section Nested

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

local notation "J" => openCube 8

def nestedSwap : C₀(J,C₀(J,V)) ≃ₗᵢ[𝕜] C₀(J,C₀(J,V)) where
  toFun f := curryC0 (pull (Homeomorph.prodComm J J) (uncurryC0 f))
  invFun f := curryC0 (pull (Homeomorph.prodComm J J) (uncurryC0 f))
  left_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  right_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  norm_map' f := by
    change ‖curryC0 (pull (Homeomorph.prodComm J J) (uncurryC0 f))‖ = ‖f‖
    rw [norm_curryC0,pull_norm]
    exact (curryEquiv (𝕜 := 𝕜) (X := J) (Y := J) (V := V)).symm.norm_map f

end Nested

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local notation "J" => openCube 8
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "L" => EquivariantHilbertModule.hilbert (tensorModule (X.suspN 8))
local notation "K" => EquivariantHilbertModule.hilbert (tensorModule X)
local notation "B₂" => C₀(J,C₀(J,X.alg.carrier))

abbrev flipSourceCycle : (X.suspN 8).Cycle ((X.suspN 8).suspN 8) :=
  bottCycle (X.suspN 8)

abbrev flipTargetCycle : (X.suspN 8).Cycle ((X.suspN 8).suspN 8) :=
  Suspension.suspCycle (X.suspN 8).admissible.2.1 8 (bottCycle X)

def flipCycleMapCLM : (flipSourceCycle X).E.hilbert.V →L[𝕜] (flipTargetCycle X).E.hilbert.V :=
  nestedSwap.toLinearIsometry.toContinuousLinearMap.comp
    (constField (Y := J) (flipTensorEquiv X).toLinearIsometry.toContinuousLinearMap)

theorem flipCycleMapCLM_surjective : Function.Surjective (flipCycleMapCLM X) := by
  intro y
  obtain ⟨z,rfl⟩ := (nestedSwap (𝕜 := 𝕜) (V := (K).V)).surjective y
  refine ⟨constField (Y := J) (flipTensorEquiv X).symm.toLinearIsometry.toContinuousLinearMap z,?_⟩
  apply ZeroAtInftyContinuousMap.ext
  intro t
  apply ZeroAtInftyContinuousMap.ext
  intro s
  change flipTensorEquiv X ((flipTensorEquiv X).symm (z s)) t = z s t
  rw [LinearIsometryEquiv.apply_symm_apply]

local instance flipCycleSourceCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance flipCycleSuspCStar : Fact (IsCStar 𝕜 (X.suspN 8).alg.carrier) := ⟨(X.suspN 8).admissible.2.1⟩

def flipCycleMap : Gluing.CycleMap (flipHom X) (flipSourceCycle X) (flipTargetCycle X) where
  map := flipCycleMapCLM X
  right b x := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change flipTensorEquiv X ((L).right ((show B₂ from b) s) ((show C₀(J,(L).V) from x) s)) t =
      (K).right ((show B₂ from (flipHom X).toHom b) t s) (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t)
    erw [flipHom_apply X (show B₂ from b) t s]
    rw [flipTensorEquiv_eval,flipTensorEquiv_eval]
    exact coeffMap_right H (cubeEval X t).toHom (cubeEval X t).norm_le ((show C₀(J,(L).V) from x) s) ((show B₂ from b) s)
  inner x y := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change (K).inner (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t) (flipTensorEquiv X ((show C₀(J,(L).V) from y) s) t) =
      (show B₂ from (flipHom X).toHom ((flipSourceCycle X).E.hilbert.inner x y)) t s
    erw [flipHom_apply X (show B₂ from (flipSourceCycle X).E.hilbert.inner x y) t s]
    exact congrArg (fun a : C₀(J,X.alg.carrier) => a t) (flipTensorEquiv_inner X ((show C₀(J,(L).V) from x) s) ((show C₀(J,(L).V) from y) s))
  action k x := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change flipTensorEquiv X ((tensorModule (X.suspN 8)).act k ((show C₀(J,(L).V) from x) s)) t =
      (tensorModule X).act k (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t)
    rw [flipTensorEquiv_eval,flipTensorEquiv_eval]
    exact tensorMap_action (cubeEval X t) k ((show C₀(J,(L).V) from x) s)
  grading x := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change flipTensorEquiv X ((matrixAmp (X.suspN 8) (BottMatrix.parity 𝕜)).val ((show C₀(J,(L).V) from x) s)) t =
      (matrixAmp X (BottMatrix.parity 𝕜)).val (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t)
    rw [flipTensorEquiv_eval,flipTensorEquiv_eval]
    exact tensorMap_matrix (cubeEval X t) _ ((show C₀(J,(L).V) from x) s)
  rep a x := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change flipTensorEquiv X ((repBase (X.suspN 8) a).val ((show C₀(J,(L).V) from x) s)) t =
      (repBase X ((show C₀(J,X.alg.carrier) from a) t)).val (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t)
    rw [flipTensorEquiv_eval,flipTensorEquiv_eval]
    exact tensorMap_rep (cubeEval X t) a ((show C₀(J,(L).V) from x) s)
  operator x := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change flipTensorEquiv X ((opPoint (X.suspN 8) s).val ((show C₀(J,(L).V) from x) s)) t =
      (opPoint X s).val (flipTensorEquiv X ((show C₀(J,(L).V) from x) s) t)
    rw [flipTensorEquiv_eval,flipTensorEquiv_eval]
    exact tensorMap_matrix (cubeEval X t) (BottRadial.cubeBounded 𝕜 s) ((show C₀(J,(L).V) from x) s)

local instance flipTargetStarRing : StarRing
    (c0Module (X.suspN 8).admissible.2.1 (moduleE X).hilbert J).adjointable :=
  Suspension.c0Module_starRing _ _ _

theorem flipTargetCycle_sa : star (flipTargetCycle X).operator = (flipTargetCycle X).operator := by
  change star (constHom (X.suspN 8).admissible.2.1 (moduleE X).hilbert J (operator X)) =
    constHom (X.suspN 8).admissible.2.1 (moduleE X).hilbert J (operator X)
  exact (map_star (constHom (X.suspN 8).admissible.2.1 (moduleE X).hilbert J) (operator X)).symm.trans
    (congrArg (constHom (X.suspN 8).admissible.2.1 (moduleE X).hilbert J) (operator_star X))

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem beta_suspension :
    (suspensionN 8).map (beta.app X) = beta.app (X.suspN 8) := by
  let f := flipHom X
  have hsurj : Function.Surjective (flipCycleMap X).map := flipCycleMapCLM_surjective X
  have hfull := (flipCycleMap X).full_of_surjective hsurj
  have hp := Factorization.pushWitnessProduct (flipSourceCycle X).toKasparovCycle f.toHom
    f.norm_le f.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike ((X.suspN 8).suspN 8).admissible.2.1)
    (flipTargetCycle X).toKasparovCycle (operator_star (X.suspN 8)) (flipTargetCycle_sa X)
    ((flipCycleMap X).witness hfull)
  have he : cls (flipSourceCycle X) ≫ ofHom f = cls (flipTargetCycle X) := by
    rw [ofHom_eq_cls_selfHomCycle]
    exact comp_eq_of_isKasparovProduct _ _ _ hp
  rw [show ofHom f = 𝟙 _ from ofHom_flipHom X,Category.comp_id] at he
  change cls (flipTargetCycle X) = cls (flipSourceCycle X)
  exact he.symm

end Bost.KK.BottCycle

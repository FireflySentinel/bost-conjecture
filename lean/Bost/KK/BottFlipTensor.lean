module

public import Bost.KK.BottNaturalityMap
public import Bost.KK.BottCycleEssential
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty

namespace Bost.KK.BottCycle

open Analytic Statement Criterion.Universal Suspension BottTensor

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


local notation "A" => X.alg.carrier
local notation "B₀" => GAlgebra.carrier (Obj.alg (X.suspN 8))
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "J" => openCube 8
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := GAlgebra.carrier (Obj.alg (X.suspN 8)))
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)
local notation "L" => EquivariantHilbertModule.hilbert (tensorModule (X.suspN 8))
local notation "K" => EquivariantHilbertModule.hilbert (tensorModule X)
local notation "Q" => EquivariantHilbertModule.hilbert (moduleE X)

local instance flipTensorSourceCStar : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
local instance flipTensorSuspCStar : Fact (IsCStar 𝕜 B₀) := ⟨(X.suspN 8).admissible.2.1⟩

def flipSource (p : H × B₀) : (L).V := HilbertTensor.tmul M H p.1 p.2

def flipTarget (p : H × B₀) : (Q).V :=
  constField (Y := J) (HilbertTensor.tmul N H p.1) (show C₀(J,A) from p.2)

theorem flipSource_dense : Dense (Submodule.span 𝕜 (range (flipSource X)) : Set (L).V) :=
  HilbertTensor.dense_span_tmul M H

theorem flipTarget_dense : Dense (Submodule.span 𝕜 (range (flipTarget X)) : Set (Q).V) := by
  let R := Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul N H p.1 p.2)
  let S := Submodule.span 𝕜 (range (flipTarget X))
  have hd : Dense (R : Set (K).V) := HilbertTensor.dense_span_tmul N H
  apply (dense_weighted (𝕜 := 𝕜) (Y := J) hd).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,g,h,rfl⟩
  change weightedCLM X (g*star h) w ∈ S
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨v,b⟩,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨(v,weighted (g*star h) b),?_⟩
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change HilbertTensor.tmul N H v ((g t * star (h t)) • b) =
      (g t * star (h t)) • HilbertTensor.tmul N H v b
    exact map_smul _ _ _
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact S.smul_mem r hx

theorem flipGenerators_inner (p q : H × B₀) :
    (Q).inner (flipTarget X p) (flipTarget X q) = (L).inner (flipSource X p) (flipSource X q) := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (K).inner (HilbertTensor.tmul N H p.1 ((show C₀(J,A) from p.2) t))
      (HilbertTensor.tmul N H q.1 ((show C₀(J,A) from q.2) t)) =
    (show C₀(J,A) from (L).inner (HilbertTensor.tmul M H p.1 p.2) (HilbertTensor.tmul M H q.1 q.2)) t
  rw [HilbertTensor.inner_tmul,HilbertTensor.inner_tmul]
  rfl

def flipTensorEquiv : (L).V ≃ₗᵢ[𝕜] (Q).V :=
  Uniqueness.spanEquiv L Q (flipSource X) (flipTarget X) (flipSource_dense X)
    (flipTarget_dense X) (flipGenerators_inner X)

theorem flipTensorEquiv_tmul (v : H) (a : B₀) :
    flipTensorEquiv X (HilbertTensor.tmul M H v a) = flipTarget X (v,a) :=
  Uniqueness.spanEquiv_apply L Q (flipSource X) (flipTarget X) (flipSource_dense X)
    (flipTarget_dense X) (flipGenerators_inner X) (v,a)

theorem flipTensorEquiv_inner (x y : (L).V) :
    (Q).inner (flipTensorEquiv X x) (flipTensorEquiv X y) = (L).inner x y :=
  Uniqueness.spanEquiv_inner L Q (flipSource X) (flipTarget X) (flipSource_dense X)
    (flipTarget_dense X) (flipGenerators_inner X) x y

def cubeEval (t : J) : EquivHom (X.suspN 8) X where
  toHom :=
    { toFun := fun a => (show C₀(J,A) from a) t
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

def flipEvalCLM (t : J) : (Q).V →L[𝕜] (K).V :=
  (BoundedContinuousFunction.evalCLM 𝕜 t).comp toBCFCLM

theorem flipTensorEquiv_eval (x : (L).V) (t : J) :
    flipTensorEquiv X x t = tensorMap (cubeEval X t) x := by
  have h : (flipEvalCLM X t).comp (flipTensorEquiv X).toLinearIsometry.toContinuousLinearMap =
      tensorMap (cubeEval X t) := by
    apply ext_tmul_to H
    intro v a
    change flipTensorEquiv X (HilbertTensor.tmul M H v a) t =
      tensorMap (cubeEval X t) (HilbertTensor.tmul M H v a)
    rw [flipTensorEquiv_tmul,tensorMap_tmul]
    rfl
  exact DFunLike.congr_fun h x

end Bost.KK.BottCycle

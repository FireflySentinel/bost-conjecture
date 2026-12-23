module

public import Bost.Almost.C0ConstantTensor
public import Bost.KK.InductionTensorFlipCore
public import Bost.Analytic.KasparovCoefficientEquiv
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open scoped ZeroAtInfty

namespace Bost.KK.External.ConstantTensor

universe u

variable {X B D : Type u} [TopologicalSpace X] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra D]

local notation "S" => C₀(X,B)

theorem constantTensorHom_injective :
    Function.Injective (constantTensorHom (X := X) (N := B) (D := D)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply minimalMapBoth_jointly_injective_left (c0EvalHom B)
  · intro a r hr h
    exact (BoundedContinuousFunction.norm_le hr).mpr h
  · intro x
    exact congrArg (fun f : C₀(X,MinimalTensor B D) => f x) hz

variable [T2Space X] [LocallyCompactSpace X]

def constantTensorEquiv : IsometricStarAlgebraEquiv ℂ (MinimalTensor S D) (C₀(X,MinimalTensor B D)) where
  toLinearIsometryEquiv := by
    let hom := constantTensorHom (X := X) (N := B) (D := D)
    let linear : MinimalTensor S D →ₗ[ℂ] C₀(X,MinimalTensor B D) :=
      { toFun := hom
        map_add' := hom.toNonUnitalAlgHom.map_add'
        map_smul' := hom.toNonUnitalAlgHom.map_smul' }
    exact
      { toLinearEquiv := LinearEquiv.ofBijective linear
          ⟨constantTensorHom_injective,constantTensorHom_surjective⟩
        norm_map' := NonUnitalStarAlgHom.norm_map hom constantTensorHom_injective }
  map_mul := map_mul constantTensorHom
  map_star := map_star constantTensorHom

@[simp] theorem constantTensorEquiv_apply (z : MinimalTensor S D) (x : X) :
    (constantTensorEquiv (X := X) (B := B) (D := D)).toLinearIsometryEquiv z x =
      constantEval x z := rfl

end Bost.KK.External.ConstantTensor

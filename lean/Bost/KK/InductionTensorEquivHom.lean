module

public import Bost.KK.InductionTensorCoefficientIso
public import Bost.KK.Pullback
public import Bost.KK.InductionNull
public import Bost.KK.External.TensorZero
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open Bost.Analytic Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [hClosed : IsClosed (K : Set G)]
  (A : Obj.{max u v} ℂ G) (B C : Obj.{max u v} ℂ K)

local notation "α" => A.alg.action
local notation "β" => B.alg.action
local notation "S" => MinimalTensor A.alg.carrier (Induced K B.alg.action)
local notation "M" => MinimalTensor A.alg.carrier B.alg.carrier

attribute [local instance] inducedTensorRestrictPreservesStar inducedTensorEvaluationCStar
attribute [local irreducible] spatialAmbientCStar inducedTensorRawHom
  OAI.WeakPureInfiniteness.minimalTensorSubalgebra

local instance : LocallyCompactSpace K := hClosed.locallyCompactSpace

def inducedTensorCarrierHom :
    MinimalTensor A.alg.carrier (B.ind.{u,v} K).alg.carrier →⋆ₙₐ[ℂ] S where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def inducedTensorShrinkDown :
    (A.tensor.{max u v} (B.ind.{u,v} K)).alg.carrier →⋆ₙₐ[ℂ] MinimalTensor A.alg.carrier (B.ind.{u,v} K).alg.carrier :=
  shrinkDown

def inducedTensorInnerHom := (inducedTensorCarrierHom K A B).comp (inducedTensorShrinkDown K A B)

def inducedTensorOuterHom (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z)) : S →⋆ₙₐ[ℂ] (C.ind.{u,v} K).alg.carrier :=
  inducedTensorRawHom K α β j C.alg.action hj

def inducedTensorToHom (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z)) :
    (A.tensor.{max u v} (B.ind.{u,v} K)).alg.carrier →⋆ₙₐ[ℂ] (C.ind.{u,v} K).alg.carrier :=
  (inducedTensorOuterHom.{u,v} K A B C j hj).comp (inducedTensorInnerHom.{u,v} K A B)

theorem inducedTensorInnerHom_equivariant (g : G) (z : (A.tensor.{max u v} (B.ind.{u,v} K)).alg.carrier) :
    inducedTensorInnerHom.{u,v} K A B ((A.tensor.{max u v} (B.ind.{u,v} K)).alg.action g z) =
      minimalAction α (inducedAction K β) g (inducedTensorInnerHom.{u,v} K A B z) :=
  show shrinkEquiv ((A.tensor.{max u v} (B.ind.{u,v} K)).alg.action g z) =
      minimalAction α (inducedAction K β) g (shrinkEquiv z) from Equiv.apply_symm_apply _ _

theorem inducedTensorOuterHom_equivariant (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (g : G) (w : S) :
    inducedTensorOuterHom.{u,v} K A B C j hj (minimalAction α (inducedAction K β) g w) =
      (C.ind.{u,v} K).alg.action g (inducedTensorOuterHom.{u,v} K A B C j hj w) :=
  inducedTensorRawHom_equivariant K α β j C.alg.action hj g w

end Bost.KK.External

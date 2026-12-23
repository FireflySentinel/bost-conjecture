module

public import Bost.KK.External.TensorObject
public import Bost.Almost.C0ConstantTensor
public import Bost.Criterion.Gamma.C0Post

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open KK KK.External KK.External.ConstantTensor OAI.WeakPureInfiniteness

universe u

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {Z R : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
  [TopologicalSpace.SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra R]
  [TopologicalSpace.SeparableSpace R]

def scalarLift : ℂ →⋆ₙₐ[ℂ] CUnit.{u} where
  toFun := ULift.up
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def sectionInput : External.Tensor C₀(Z,ℂ) R →⋆ₙₐ[ℂ] MinimalTensor C₀(Z,CUnit.{u}) R :=
  NonUnitalStarAlgHom.comp
    (minimalMapBoth (c0Post (Z := Z) scalarLift) (NonUnitalStarAlgHom.id ℂ R))
    (shrinkDown (X := MinimalTensor C₀(Z,ℂ) R))

def sectionMiddle : MinimalTensor C₀(Z,CUnit.{u}) R →⋆ₙₐ[ℂ] C₀(Z,MinimalTensor CUnit.{u} R) :=
  constantTensorHom (X := Z) (N := CUnit.{u}) (D := R)

def sectionOutput : C₀(Z,MinimalTensor CUnit.{u} R) →⋆ₙₐ[ℂ] C₀(Z,R) :=
  c0Post (NonUnitalStarAlgHom.comp (unitTensorInverse R) (shrinkUp (X := MinimalTensor CUnit.{u} R)))

def sectionMap : External.Tensor C₀(Z,ℂ) R →⋆ₙₐ[ℂ] C₀(Z,R) :=
  NonUnitalStarAlgHom.comp sectionOutput
    (NonUnitalStarAlgHom.comp (sectionMiddle (Z := Z) (R := R)) sectionInput)

end Bost.Criterion.Gamma

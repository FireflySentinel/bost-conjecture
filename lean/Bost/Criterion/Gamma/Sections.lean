module

public import Bost.Criterion.Gamma.SectionMap
public import Bost.Analytic.C0CoefficientTensor
public import Bost.Analytic.C0CoefficientTensor

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open KK KK.External KK.External.ConstantTensor OAI.WeakPureInfiniteness Analytic

universe u

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {Z R : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
  [TopologicalSpace.SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra R]
  [TopologicalSpace.SeparableSpace R]

omit [T2Space Z] [LocallyCompactSpace Z] in
theorem sectionInput_elementary (f : C₀(Z,ℂ)) (x : R) :
    sectionInput (shrinkUp (minimalElementary f x)) =
      minimalElementary (c0Post scalarLift f) x := by
  have h₁ : shrinkDown (shrinkUp (minimalElementary f x)) = minimalElementary f x :=
    shrinkEquiv.apply_symm_apply _
  exact (congrArg (minimalMapBoth (c0Post (Z := Z) scalarLift)
    (NonUnitalStarAlgHom.id ℂ R)) h₁).trans (minimalMapBoth_elementary _ _ _ _)

omit [T2Space Z] [LocallyCompactSpace Z] in
theorem sectionMap_elementary (f : C₀(Z,ℂ)) (x : R) :
    sectionMap (shrinkUp (minimalElementary f x)) = scalarCoefficientSection f x := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  have h₁ : sectionMiddle (sectionInput (shrinkUp (minimalElementary f x))) z =
      minimalElementary (ULift.up (f z) : CUnit.{u}) x := by
    rw [sectionInput_elementary]
    exact constantEval_elementary _ _ _
  change unitTensorInverse R (shrinkUp (sectionMiddle
    (sectionInput (shrinkUp (minimalElementary f x))) z)) = f z • x
  rw [h₁, unitElementary_scalar]
  exact (unitEquiv R).symm_apply_apply (f z • x)

end Bost.Criterion.Gamma

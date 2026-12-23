module

public import Bost.Amenable.Asymptotic.C0Lift
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Criterion.Gamma.Sections

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic KK KK.External OAI.WeakPureInfiniteness

universe u v w

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {Z A : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
  [TopologicalSpace.SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra A]
  [TopologicalSpace.SeparableSpace A]
  {B : Type v} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] (M : HilbertModule.{0,v,w} ℂ B)
  (ρ : C₀(Z,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : A →⋆ₙₐ[ℂ] M.adjointable)
  (hc : ∀ f a, ρ f * π a = π a * ρ f)

def moduleLift : External.Tensor C₀(Z,ℂ) A →⋆ₙₐ[ℂ] M.adjointable :=
  NonUnitalStarAlgHom.comp (Asymptotic.c0Lift ρ π hc) (sectionMap (Z := Z) (R := A))

theorem moduleLift_elementary (f : C₀(Z,ℂ)) (x : A) :
    moduleLift M ρ π hc (External.shrinkUp (minimalElementary f x)) = ρ f * π x := by
  change Asymptotic.c0Lift ρ π hc (sectionMap _) = _
  rw [sectionMap_elementary]
  exact Asymptotic.c0Lift_scalarCoefficientSection _ _ _ f x

end Bost.Criterion.Gamma

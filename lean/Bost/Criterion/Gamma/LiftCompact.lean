module

public import Bost.Criterion.Gamma.TensorInduction
public import Bost.Criterion.Gamma.ModuleLift
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public noncomputable section

open TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic KK KK.External OAI.WeakPureInfiniteness

universe w

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem lift_compact {Z A : Type w} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra A] [SeparableSpace A]
    {E : Type w} [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℂ E]
    [StarModule ℂ E] (M : HilbertModule.{0,w,w} ℂ E)
    (φ : External.Tensor C₀(Z,ℂ) A →⋆ₙₐ[ℂ] M.adjointable)
    (K : Submodule ℂ (M.V →L[ℂ] M.V)) (hK : IsClosed (K : Set (M.V →L[ℂ] M.V)))
    (he : ∀ f x, (φ (External.shrinkUp (minimalElementary f x))).val ∈ K)
    (z : External.Tensor C₀(Z,ℂ) A) : (φ z).val ∈ K := by
  have hφ : Continuous fun z => (φ z).val :=
    continuous_subtype_val.comp (AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le φ x)
  refine tensor_closed_induction (p := fun z => (φ z).val ∈ K) (hK.preimage hφ)
    ?_ ?_ ?_ he z
  · rw [map_zero]
    exact K.zero_mem
  · intro a b ha hb
    rw [map_add]
    exact K.add_mem ha hb
  · intro c a ha
    rw [map_smul]
    exact K.smul_mem c ha

theorem moduleLift_compact {Z A : Type w} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra A] [SeparableSpace A]
    {E : Type w} [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℂ E]
    [StarModule ℂ E] (M : HilbertModule.{0,w,w} ℂ E)
    (ρ : C₀(Z,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : A →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f a, ρ f * π a = π a * ρ f)
    (K : Submodule ℂ (M.V →L[ℂ] M.V)) (hK : IsClosed (K : Set (M.V →L[ℂ] M.V)))
    (he : ∀ f x, (ρ f * π x).val ∈ K) (z : External.Tensor C₀(Z,ℂ) A) :
    (moduleLift M ρ π hc z).val ∈ K :=
  lift_compact M (moduleLift M ρ π hc) K hK (fun f x =>
    (congrArg (fun T : M.adjointable => T.val) (moduleLift_elementary M ρ π hc f x)) ▸ he f x) z

end Bost.Criterion.Gamma.Regular

module

public import Bost.Criterion.Gamma.LiftCompact
public import Bost.KK.External.TensorAction

@[expose] public noncomputable section

open TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic KK KK.External OAI.WeakPureInfiniteness

universe w

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem moduleLift_equivariant {Z A : Type w} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [SeparableSpace C₀(Z,ℂ)] [NonUnitalCStarAlgebra A] [SeparableSpace A]
    {E : Type w} [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℂ E]
    [StarModule ℂ E] (M : HilbertModule.{0,w,w} ℂ E)
    (ρ : C₀(Z,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : A →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f a, ρ f * π a = π a * ρ f)
    {G : Type*} [Group G] (α : IsometricAction ℂ G C₀(Z,ℂ)) [α.PreservesStar]
    (β : IsometricAction ℂ G A) [β.PreservesStar] (hβ : ∀ g x, β g x = x) (g : G)
    (F : (M.V →L[ℂ] M.V) →L[ℂ] (M.V →L[ℂ] M.V))
    (he : ∀ f x, F (ρ f * π x).val = (ρ (α g f) * π x).val)
    (z : External.Tensor C₀(Z,ℂ) A) :
    F (moduleLift M ρ π hc z).val = (moduleLift M ρ π hc (External.tensorAction α β g z)).val := by
  have hφ : Continuous fun z => (moduleLift M ρ π hc z).val :=
    continuous_subtype_val.comp
      (AddMonoidHomClass.continuous_of_bound (moduleLift M ρ π hc) 1 fun x => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le (moduleLift M ρ π hc) x)
  have hact : Continuous fun z => External.tensorAction α β g z :=
    (AddMonoidHomClass.isometry_of_norm ((External.tensorAction α β).toMonoidHom g)
      ((External.tensorAction α β).norm_apply g)).continuous
  refine tensor_closed_induction (p := fun z => F (moduleLift M ρ π hc z).val =
    (moduleLift M ρ π hc (External.tensorAction α β g z)).val)
    (isClosed_eq (F.continuous.comp hφ) (hφ.comp hact)) ?_ ?_ ?_ (fun f x => ?_) z
  · have h : External.tensorAction α β g (0 : External.Tensor C₀(Z,ℂ) A) = 0 :=
      map_zero ((External.tensorAction α β).toMonoidHom g)
    rw [h, map_zero]
    exact map_zero F
  · intro a b ha hb
    have h : External.tensorAction α β g (a+b) =
        External.tensorAction α β g a + External.tensorAction α β g b :=
      map_add ((External.tensorAction α β).toMonoidHom g) a b
    rw [h, map_add, map_add]
    change F ((moduleLift M ρ π hc a).val + (moduleLift M ρ π hc b).val) = _
    rw [map_add, ha, hb]
    rfl
  · intro c a ha
    have h : External.tensorAction α β g (c • a) = c • External.tensorAction α β g a :=
      (External.tensorAction α β).map_smul g c a
    rw [h, map_smul, map_smul]
    change F (c • (moduleLift M ρ π hc a).val) = _
    rw [map_smul, ha]
    rfl
  · have h : External.tensorAction α β g (External.shrinkUp (minimalElementary f x)) =
        External.shrinkUp (minimalElementary (α g f) (β g x)) := by
      change External.shrinkEquiv.symm (minimalAction α β g
        (External.shrinkEquiv (External.shrinkEquiv.symm (minimalElementary f x)))) = _
      rw [Equiv.apply_symm_apply, minimalAction_elementary]
      rfl
    rw [h, moduleLift_elementary, moduleLift_elementary, hβ]
    exact he f x

end Bost.Criterion.Gamma.Regular

module

public import Bost.Criterion.Gamma.CornerObject
public import Bost.Criterion.Gamma.GenericCycle

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.Group KK.External Haar KK.Factorization Criterion.Universal
  OAI.WeakPureInfiniteness

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def genericLinkAction {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f) :
    ((spaceObj ℂ Y).tensor Q).alg.carrier →⋆ₙₐ[ℂ] E.adjointable :=
  moduleLift E ρ π comm

theorem genericLinkAction_bound {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f) (z) :
    ‖genericLinkAction.{u,v} Y Q D E ρ π comm z‖ ≤ ‖z‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ z

theorem genericLinkAction_equivariant {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f)
    (act : G → E.V ≃ₗᵢ[ℂ] E.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (E.right b x) = E.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, E.inner (act g x) (act g y) = D.alg.action g (E.inner x y))
    (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    [(Regular.genericModule D E act act_one act_mul act_right act_inner).StronglyContinuous] (g : G) (z) :
    (Regular.genericModule D E act act_one act_mul act_right act_inner).translate g (genericLinkAction.{u,v} Y Q D E ρ π comm z) =
      genericLinkAction.{u,v} Y Q D E ρ π comm (((spaceObj ℂ Y).tensor Q).alg.action g z) :=
  have : (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)).PreservesStar :=
    Statement.functionAlgebra_preservesStar Y
  Subtype.ext (Regular.moduleLift_equivariant E ρ π comm
    (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
    Q.alg.action hQ g ((Regular.genericModule D E act act_one act_mul act_right act_inner).translateMap g)
    (fun f x => ContinuousLinearMap.ext (he g f x)) z)

theorem genericLinkAction_compact {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f)
    (hK : ∀ f x, (ρ f * π x).val ∈ E.compactOperators) (z) :
    (genericLinkAction.{u,v} Y Q D E ρ π comm z).val ∈ E.compactOperators :=
  have hcl : IsClosed (E.compactOperators : Set (E.V →L[ℂ] E.V)) :=
    Submodule.isClosed_topologicalClosure _
  Regular.moduleLift_compact E ρ π comm E.compactOperators hcl hK z

def genericLinkData {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (act : G → E.V ≃ₗᵢ[ℂ] E.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (E.right b x) = E.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, E.inner (act g x) (act g y) = D.alg.action g (E.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : E.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f)
    (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ E.compactOperators) : CornerData D :=
  haveI : (Regular.genericModule D E act act_one act_mul act_right act_inner).StronglyContinuous := ⟨act_cont⟩
  linkCorner (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (Regular.genericModule D E act act_one act_mul act_right act_inner) hM (genericLinkAction.{u,v} Y Q D E ρ π comm)
    (genericLinkAction_bound.{u,v} Y Q D E ρ π comm)
    (genericLinkAction_equivariant.{u,v} Y Q D E ρ π comm act act_one act_mul act_right act_inner hQ he)
    (genericLinkAction_compact.{u,v} Y Q D E ρ π comm hK)

def genericLinkInclusion {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (act : G → E.V ≃ₗᵢ[ℂ] E.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (E.right b x) = E.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, E.inner (act g x) (act g y) = D.alg.action g (E.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : E.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f)
    (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ E.compactOperators) :
    EquivHom D (compactObj (genericLinkData.{u,v} Y Q D E act act_one act_mul act_right act_inner act_cont hM ρ π comm hQ he hK).E) :=
  (genericLinkData.{u,v} Y Q D E act act_one act_mul act_right act_inner act_cont hM ρ π comm hQ he hK).corner

def genericLinkPush {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (E : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (act : G → E.V ≃ₗᵢ[ℂ] E.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (E.right b x) = E.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, E.inner (act g x) (act g y) = D.alg.action g (E.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : E.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] E.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] E.adjointable)
    (comm : ∀ f x, ρ f * π x = π x * ρ f)
    (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ E.compactOperators) :
    EquivHom ((spaceObj ℂ Y).tensor Q) (compactObj (genericLinkData.{u,v} Y Q D E act act_one act_mul act_right act_inner act_cont hM ρ π comm hQ he hK).E) :=
  haveI : (Regular.genericModule D E act act_one act_mul act_right act_inner).StronglyContinuous := ⟨act_cont⟩
  linkHom (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (Regular.genericModule D E act act_one act_mul act_right act_inner) hM (genericLinkAction.{u,v} Y Q D E ρ π comm)
    (genericLinkAction_bound.{u,v} Y Q D E ρ π comm)
    (genericLinkAction_equivariant.{u,v} Y Q D E ρ π comm act act_one act_mul act_right act_inner hQ he)
    (genericLinkAction_compact.{u,v} Y Q D E ρ π comm hK)

end Bost.Criterion.Gamma

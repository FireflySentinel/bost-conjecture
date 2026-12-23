module

public import Bost.Criterion.Gamma.GenericCycle

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement KK KK.External Criterion.Haar

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  (Y : CocompactSubspace G S)

theorem genericClass_congr (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x)
    (hM : M.CountablyGenerated)
    (ρ ρ' : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (e : ρ = ρ')
    (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hc' : ∀ f x, ρ' f * π x = π x * ρ' f)
    (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x T, act g ((ρ f * π x).val (act g⁻¹ T)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val T)
    (he' : ∀ (g : G) (f : C₀(Y,ℂ)) x T, act g ((ρ' f * π x).val (act g⁻¹ T)) =
      (ρ' (Analytic.translateZeroAtInfty g f) * π x).val T)
    (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators)
    (hK' : ∀ f x, (ρ' f * π x).val ∈ M.compactOperators) :
    genericClass Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK =
      genericClass Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ' π hc' hQ he'
        hK' := by
  subst e
  rfl

end Bost.Criterion.Gamma.Regular

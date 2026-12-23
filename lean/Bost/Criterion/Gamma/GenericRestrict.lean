module

public import Bost.Criterion.Gamma.RestrictLemmas

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement KK KK.External Criterion.Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  (Y W : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
  (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
  (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
  (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
  (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
  (act_cont : ∀ x, Continuous fun g => act g x)
  (hM : M.CountablyGenerated)
  (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
  (hc : ∀ f x, ρ f * π x = π x * ρ f)
  (hQ : ∀ (g : G) x, Q.alg.action g x = x)
  (he : ∀ (g : G) (f : C₀(Y,ℂ)) x T, act g ((ρ f * π x).val (act g⁻¹ T)) =
    (ρ (Analytic.translateZeroAtInfty g f) * π x).val T)
  (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators)
  (hess : Dense (Submodule.span ℂ {v : M.V | ∃ f x T, (ρ f * π x).val T = v} : Set M.V))

include hess in
theorem genericClass_restrict (h : Y ≤ W) :
    ofHom (Obj.tensorRightHom Q (restrict (𝕜 := ℂ) h)) ≫
        genericClass Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK =
      genericClass W Q D M act act_one act_mul act_right act_inner act_cont hM
        (ρ.comp (restrict (𝕜 := ℂ) h).toHom) π (fun f x => hc _ x) hQ
        (fun g f x T => by
          refine (he g ((restrict (𝕜 := ℂ) h).toHom f) x T).trans ?_
          exact congrArg (fun a => (ρ a * π x).val T)
            ((restrict (𝕜 := ℂ) h).equivariant g f).symm)
        (fun f x => hK _ x) := by
  unfold genericClass
  refine (KK.ofHom_comp_cls_pullback (X := (spaceObj ℂ W).tensor Q)
    (Y := (spaceObj ℂ Y).tensor Q) (Z := D) (Obj.tensorRightHom Q (restrict (𝕜 := ℂ) h))
    (genericCycle Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK)
    (star_zero _) (genericCycle_essential Y Q D M act act_one act_mul act_right act_inner
      act_cont hM ρ π hc hQ he hK hess)).trans (congrArg cls ?_)
  have key : (spaceLift Y Q D M ρ π hc).comp
      (Obj.tensorRightHom Q (restrict (𝕜 := ℂ) h)).toHom =
        spaceLift W Q D M (ρ.comp (restrict (𝕜 := ℂ) h).toHom) π (fun f x => hc _ x) :=
    tensorRightHom_comp_eq Q D M (restrict (𝕜 := ℂ) h) _ _ fun a b => by
      refine (spaceLift_elementary Y Q D M ρ π hc _ b).trans ?_
      exact (spaceLift_elementary W Q D M (ρ.comp (restrict (𝕜 := ℂ) h).toHom) π
        (fun f x => hc _ x) a b).symm
  have : (genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous :=
    ⟨act_cont⟩
  have : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
  exact compactRep_homPullback (α' := ((spaceObj ℂ W).tensor Q).alg.action)
    (β := D.alg.action) (genericModule D M act act_one act_mul act_right act_inner) hM
    (spaceLift Y Q D M ρ π hc) _ _ _ (Obj.tensorRightHom Q (restrict (𝕜 := ℂ) h)).toHom _ _
    (spaceLift W Q D M (ρ.comp (restrict (𝕜 := ℂ) h).toHom) π (fun f x => hc _ x)) key _ _ _

end Bost.Criterion.Gamma.Regular

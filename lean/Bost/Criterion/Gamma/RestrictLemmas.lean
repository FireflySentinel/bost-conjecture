module

public import Bost.Criterion.Gamma.GenericCycle
public import Bost.KK.Descent.SourceClass
public import Bost.Criterion.Gamma.TensorInduction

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
  (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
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

omit [T2Space G] [SecondCountableTopology G] in
include hess in
theorem genericCycle_essential : KK.Essential (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (genericCycle Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK) := by
  refine hess.mono (Submodule.span_mono ?_)
  rintro _ ⟨f, x, T, rfl⟩
  exact ⟨(External.shrinkUp (minimalElementary f x), T),
    congrArg (fun R : M.adjointable => R.val T) (moduleLift_elementary M ρ π hc f x)⟩

theorem compactRep_homPullback {𝕜 : Type} [RCLike 𝕜] {H A A' B : Type*} [Group H]
    [TopologicalSpace H] [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [NonUnitalNormedRing A'] [StarRing A'] [CStarRing A'] [NormedSpace 𝕜 A']
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
    {α : IsometricAction 𝕜 H A} {α' : IsometricAction 𝕜 H A'} {β : IsometricAction 𝕜 H B}
    [α.StronglyContinuous] [α'.StronglyContinuous] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous] (hE : E.hilbert.CountablyGenerated)
    (φ : A →⋆ₙₐ[𝕜] E.hilbert.adjointable) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (heφ : ∀ (g : H) a, E.translate g (φ a) = φ (α g a))
    (hφC : ∀ a, (φ a).val ∈ E.hilbert.compactOperators)
    (f : A' →⋆ₙₐ[𝕜] A) (hn : ∀ a, ‖f a‖ ≤ ‖a‖) (he : ∀ (g : H) a, f (α' g a) = α g (f a))
    (φ' : A' →⋆ₙₐ[𝕜] E.hilbert.adjointable) (h : φ.comp f = φ') (hφ' : ∀ a, ‖φ' a‖ ≤ ‖a‖)
    (heφ' : ∀ (g : H) a, E.translate g (φ' a) = φ' (α' g a))
    (hφC' : ∀ a, (φ' a).val ∈ E.hilbert.compactOperators) :
    (Factorization.compactRepContinuous (α := α) (β := β) E hE φ hφ heφ hφC).homPullback f hn he =
      Factorization.compactRepContinuous (α := α') (β := β) E hE φ' hφ' heφ' hφC' := by
  subst h
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tensorRightHom_comp_eq {X X' : Obj.{max u v} ℂ G} (f : EquivHom X' X)
    (φ : (X.tensor Q).alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (φ' : (X'.tensor Q).alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (h : ∀ a b, φ (External.shrinkUp (minimalElementary (f.toHom a) b)) =
      φ' (External.shrinkUp (minimalElementary a b))) :
    φ.comp (Obj.tensorRightHom Q f).toHom = φ' := by
  let ψ : External.Tensor X'.alg.carrier Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable :=
    φ.comp (Obj.tensorRightHom Q f).toHom
  let χ : External.Tensor X'.alg.carrier Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable := φ'
  have hψ : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ψ x
  have hχ : Continuous χ := AddMonoidHomClass.continuous_of_bound χ 1 fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le χ x
  refine NonUnitalStarAlgHom.ext fun (z : External.Tensor X'.alg.carrier Q.alg.carrier) => ?_
  change ψ z = χ z
  refine tensor_closed_induction (A := X'.alg.carrier) (B := Q.alg.carrier)
    (p := fun z => ψ z = χ z) (isClosed_eq hψ hχ) ?_ ?_ ?_ (fun a b => ?_) z
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c a ha
    rw [map_smul, map_smul, ha]
  · change φ (External.tensorMap f.toHom (NonUnitalStarAlgHom.id ℂ Q.alg.carrier)
      (External.shrinkUp (minimalElementary a b))) = _
    rw [External.tensorMap_elem]
    exact h a b

def spaceLift (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) :
    ((spaceObj ℂ Y).tensor Q).alg.carrier →⋆ₙₐ[ℂ] M.adjointable :=
  moduleLift M ρ π hc

omit [T2Space G] [SecondCountableTopology G] in
theorem spaceLift_elementary (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable)
    (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable) (hc : ∀ f x, ρ f * π x = π x * ρ f)
    (a : C₀(Y,ℂ)) (b : Q.alg.carrier) :
    spaceLift Y Q D M ρ π hc (External.shrinkUp (minimalElementary a b)) = ρ a * π b :=
  moduleLift_elementary M ρ π hc a b

end Bost.Criterion.Gamma.Regular

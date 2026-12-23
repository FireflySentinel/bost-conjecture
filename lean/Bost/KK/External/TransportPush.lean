module

public import Bost.KK.External.HomotopyTransport
public import Bost.KK.Descent.PushWitness

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u


variable {G A A' B B' C C' : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] [SeparableSpace B']
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra C'] [SeparableSpace C']
  {α : IsometricAction ℂ G A} {α' : IsometricAction ℂ G A'} [α'.StronglyContinuous]
  {β : IsometricAction ℂ G B} {β' : IsometricAction ℂ G B'}
  {γ : IsometricAction ℂ G C} {γ' : IsometricAction ℂ G C'}
  (p : ContinuousKasparovCycle α β) (z : ContinuousKasparovCycle α γ)
  (φ : A' →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (α' g a) = α g (φ a))
  (η : B →⋆ₙₐ[ℂ] C) (η' : B' →⋆ₙₐ[ℂ] C')
  (b : IsometricStarAlgebraEquiv ℂ B B') (c : IsometricStarAlgebraEquiv ℂ C C')
  (hb : ∀ g x, b.toLinearIsometryEquiv (β g x) = β' g (b.toLinearIsometryEquiv x))
  (hc : ∀ g x, c.toLinearIsometryEquiv (γ g x) = γ' g (c.toLinearIsometryEquiv x))
  (hη : ∀ x, c.toLinearIsometryEquiv (η x) = η' (b.toLinearIsometryEquiv x))
  (h : KasparovCycle.PushWitness p.toKasparovCycle η z.toKasparovCycle)

local notation "P" => transportCycle p b hb φ hφ
local notation "Z" => transportCycle z c hc φ hφ
local notation "D" => c.toLinearIsometryEquiv

def transportPushMap : (P).E.hilbert.V →L[ℂ] C' →L[ℂ] (Z).E.hilbert.V :=
  ((ContinuousLinearMap.compL ℂ C' C (Z).E.hilbert.V).flip (D).symm.toLinearIsometry.toContinuousLinearMap).comp h.T

def transportPushWitness : KasparovCycle.PushWitness (P).toKasparovCycle η' (Z).toKasparovCycle where
  T := transportPushMap p z φ hφ η b c hb hc h
  inner x y a a' := by
    change p.E.hilbert.V at x y
    change (D) (z.E.hilbert.inner (h.T x ((D).symm a)) (h.T y ((D).symm a'))) =
      star a * (η' (b.toLinearIsometryEquiv (p.E.hilbert.inner x y)) * a')
    rw [h.inner,c.map_mul,c.map_mul,c.map_star,hη,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  right x a a' := by
    change p.E.hilbert.V at x
    change h.T x ((D).symm (a*a')) = z.E.hilbert.right ((D).symm a') (h.T x ((D).symm a))
    rw [c.symm_map_mul,h.right]
  dense := by
    apply h.dense.mono (Submodule.span_mono _)
    rintro _ ⟨⟨x,a⟩,rfl⟩
    refine ⟨(x,(D) a),?_⟩
    change h.T x ((D).symm ((D) a)) = h.T x a
    rw [LinearIsometryEquiv.symm_apply_apply]
  rep a x d := h.rep (φ a) x ((D).symm d)
  grading x d := h.grading x ((D).symm d)
  act g x d := by
    change p.E.hilbert.V at x
    change z.E.act g (h.T x ((D).symm d)) = h.T (p.E.act g x) ((D).symm (γ' g d))
    rw [h.act]
    have he : γ g ((D).symm d) = (D).symm (γ' g d) := (D).injective (by
      rw [hc,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply])
    exact congrArg (h.T (p.E.act g x)) he
  operator x d := h.operator x ((D).symm d)

variable (x : ContinuousKasparovCycle α' β') (y : ContinuousKasparovCycle α' γ')
  (k : KasparovCycle.PushWitness x.toKasparovCycle η' y.toKasparovCycle)

local notation "J" => (moduleIso x.E.hilbert)
local notation "K" => (moduleIso y.E.hilbert)

def smallPushMap : (shrinkCycle.{u} x).E.hilbert.V →L[ℂ] C' →L[ℂ] (shrinkCycle.{u} y).E.hilbert.V :=
  ((ContinuousLinearMap.compL ℂ C' y.E.hilbert.V (shrinkCycle.{u} y).E.hilbert.V)
    (K).symm.toLinearIsometry.toContinuousLinearMap).comp (k.T.comp (J).toLinearIsometry.toContinuousLinearMap)

def smallPushWitness : KasparovCycle.PushWitness (shrinkCycle.{u} x).toKasparovCycle η' (shrinkCycle.{u} y).toKasparovCycle where
  T := smallPushMap.{u} η' x y k
  inner v w a a' := by
    change y.E.hilbert.inner ((K) ((K).symm (k.T ((J) v) a))) ((K) ((K).symm (k.T ((J) w) a'))) =
      star a * (η' (x.E.hilbert.inner ((J) v) ((J) w)) * a')
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,k.inner]
  right v a a' := by
    change (K).symm (k.T ((J) v) (a*a')) = (K).symm (y.E.hilbert.right a' ((K) ((K).symm (k.T ((J) v) a))))
    rw [LinearIsometryEquiv.apply_symm_apply,k.right]
  dense := by
    let L := (K).symm.toLinearIsometry.toContinuousLinearMap
    have hS : DenseRange L := (K).symm.surjective.denseRange
    let F := fun pair : x.E.hilbert.V × C' => k.T pair.1 pair.2
    have h₀ : (Submodule.span ℂ (Set.range F)).map L.toLinearMap ≤
        Submodule.span ℂ (Set.range fun pair : (shrinkCycle.{u} x).E.hilbert.V × C' => smallPushMap.{u} η' x y k pair.1 pair.2) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨⟨v,a⟩,rfl⟩,rfl⟩
      refine ⟨((J).symm v,a),?_⟩
      change (K).symm (k.T ((J) ((J).symm v)) a) = (K).symm (k.T v a)
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hD : Dense (((Submodule.span ℂ (Set.range F)).map L.toLinearMap : Submodule ℂ (shrinkCycle.{u} y).E.hilbert.V) :
        Set (shrinkCycle.{u} y).E.hilbert.V) := hS.dense_image L.continuous k.dense
    exact hD.mono (fun _ hv => h₀ hv)
  rep a v d := by
    change (K).symm (y.representation a ((K) ((K).symm (k.T ((J) v) d)))) =
      (K).symm (k.T ((J) ((J).symm (x.representation a ((J) v)))) d)
    simp only [LinearIsometryEquiv.apply_symm_apply,k.rep]
  grading v d := by
    change (K).symm (y.grading.val ((K) ((K).symm (k.T ((J) v) d)))) =
      (K).symm (k.T ((J) ((J).symm (x.grading.val ((J) v)))) d)
    simp only [LinearIsometryEquiv.apply_symm_apply,k.grading]
  act g v d := by
    change (K).symm (y.E.act g ((K) ((K).symm (k.T ((J) v) d)))) =
      (K).symm (k.T ((J) ((J).symm (x.E.act g ((J) v)))) (γ' g d))
    simp only [LinearIsometryEquiv.apply_symm_apply,k.act]
  operator v d := by
    change (K).symm (y.operator.val ((K) ((K).symm (k.T ((J) v) d)))) =
      (K).symm (k.T ((J) ((J).symm (x.operator.val ((J) v)))) d)
    simp only [LinearIsometryEquiv.apply_symm_apply,k.operator]

end Bost.KK.External

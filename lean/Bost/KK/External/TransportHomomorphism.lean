module

public import Bost.KK.External.HomotopyTransport
public import Bost.KK.Relations

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u


variable {G A B C D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  [SeparableSpace C] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {γ : IsometricAction ℂ G C} {δ : IsometricAction ℂ G D} [δ.StronglyContinuous]
  (c : ContinuousKasparovCycle α β) (e : IsometricStarAlgebraEquiv ℂ B C)
  (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = γ g (e.toLinearIsometryEquiv b))
  (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a))
  (q : A →⋆ₙₐ[ℂ] B) (r : D →⋆ₙₐ[ℂ] C)
  (hr : ∀ a, e.toLinearIsometryEquiv (q (φ a)) = r a)

local notation "E" => e.toLinearIsometryEquiv
local notation "d" => transportCycle c e he φ hφ

omit [SeparableSpace C] in
include hr in
theorem transport_isHomomorphismCycle (h : KasparovCycle.IsHomomorphismCycle q c.toKasparovCycle) :
    KasparovCycle.IsHomomorphismCycle r (transportCycle c e he φ hφ).toKasparovCycle := by
  obtain ⟨f,hf,hi,ha,hrep,hg,ho⟩ := h
  refine ⟨(E).toLinearIsometry.toContinuousLinearMap.comp f, (E).surjective.comp hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change star ((E) (f x)) * (E) (f y) = (E) (c.E.hilbert.inner x y)
    exact (congrArg (fun b : C => b * (E) (f y)) (e.map_star (f x)).symm).trans
      ((e.map_mul (star (f x)) (f y)).symm.trans (congrArg (E) (hi x y)))
  · intro g x
    change (E) (f (c.E.act g x)) = γ g ((E) (f x))
    exact (congrArg (E) (ha g x)).trans (he g (f x))
  · intro a x
    change (E) (f (c.representation (φ a) x)) = r a * (E) (f x)
    exact (congrArg (E) (hrep (φ a) x)).trans
      ((e.map_mul (q (φ a)) (f x)).trans (congrArg (fun b : C => b * (E) (f x)) (hr a)))
  · apply Subtype.ext
    exact congrArg (fun z : c.E.hilbert.adjointable => z.val) hg
  · apply Subtype.ext
    exact congrArg (fun z : c.E.hilbert.adjointable => z.val) ho

variable (z : ContinuousKasparovCycle δ γ) (h : KasparovCycle.IsHomomorphismCycle r z.toKasparovCycle)

omit [δ.StronglyContinuous] in
include h in
theorem small_isHomomorphismCycle : KasparovCycle.IsHomomorphismCycle r (shrinkCycle.{u} z).toKasparovCycle := by
  obtain ⟨f,hf,hi,ha,hrep,hg,ho⟩ := h
  let J := moduleIso.{u} z.E.hilbert
  refine ⟨f.comp J.toLinearIsometry.toContinuousLinearMap,hf.comp J.surjective, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact hi (J x) (J y)
  · intro g x
    change f (J (J.symm (z.E.act g (J x)))) = γ g (f (J x))
    rw [LinearIsometryEquiv.apply_symm_apply,ha]
  · intro a x
    change f (J (J.symm (z.representation a (J x)))) = r a * f (J x)
    rw [LinearIsometryEquiv.apply_symm_apply,hrep]
  · change shrinkAdjointable z.E.hilbert z.grading = 1
    exact (congrArg (shrinkAdjointable z.E.hilbert) hg).trans (map_one (shrinkAdjointable z.E.hilbert))
  · change shrinkAdjointable z.E.hilbert z.operator = 0
    exact (congrArg (shrinkAdjointable z.E.hilbert) ho).trans (map_zero (shrinkAdjointable z.E.hilbert))

end Bost.KK.External

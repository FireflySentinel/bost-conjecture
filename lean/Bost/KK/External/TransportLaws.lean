module

public import Bost.KK.External.HomotopyTransport

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u


variable {G A B D : Type*} {C : Type u} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  [SeparableSpace C] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {γ : IsometricAction ℂ G C} {δ : IsometricAction ℂ G D} [δ.StronglyContinuous]
  (c : ContinuousKasparovCycle α β) (e : IsometricStarAlgebraEquiv ℂ B C)
  (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = γ g (e.toLinearIsometryEquiv b))
  (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a))

local notation "p" => transportCycle c e he φ hφ
abbrev smallTransportCycle : ContinuousKasparovCycle.{_,0,_,u,u} δ γ := shrinkCycle.{u} (p)

local notation "q" => smallTransportCycle c e he φ hφ

def smallTransportIso : (q).E.hilbert.V ≃ₗᵢ[ℂ] c.E.hilbert.V := moduleIso.{u} (p).E.hilbert

local notation "L" => smallTransportIso c e he φ hφ

theorem smallTransport_rep (a : D) (x : c.E.hilbert.V) :
    (q).representation a ((L).symm x) = (L).symm (c.representation (φ a) x) := by
  change (L).symm (c.representation (φ a) ((L) ((L).symm x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem smallTransport_inner (x y : c.E.hilbert.V) :
    (q).E.hilbert.inner ((L).symm x) ((L).symm y) = e.toLinearIsometryEquiv (c.E.hilbert.inner x y) := by
  change e.toLinearIsometryEquiv (c.E.hilbert.inner ((L) ((L).symm x)) ((L) ((L).symm y))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem smallTransport_action (g : G) (x : c.E.hilbert.V) :
    (q).E.act g ((L).symm x) = (L).symm (c.E.act g x) := by
  change (L).symm (c.E.act g ((L) ((L).symm x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem smallTransport_grading (x : c.E.hilbert.V) :
    (q).grading.val ((L).symm x) = (L).symm (c.grading.val x) := by
  change (L).symm (c.grading.val ((L) ((L).symm x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem smallTransport_operator (x : c.E.hilbert.V) :
    (q).operator.val ((L).symm x) = (L).symm (c.operator.val x) := by
  change (L).symm (c.operator.val ((L) ((L).symm x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem smallTransport_star_operator (hc : star c.operator = c.operator) :
    star (q).operator = (q).operator := by
  have hp : star (p).operator = (p).operator := by
    apply Subtype.ext
    exact (HilbertModule.changeCoefficientsAdjointable_star_val c.E.hilbert e c.operator).trans
      (congrArg (fun z : c.E.hilbert.adjointable => z.val) hc)
  change star (shrinkAdjointable (p).E.hilbert (p).operator) = shrinkAdjointable (p).E.hilbert (p).operator
  exact (map_star (shrinkAdjointable (p).E.hilbert) (p).operator).symm.trans
    (congrArg (shrinkAdjointable (p).E.hilbert) hp)

end Bost.KK.External

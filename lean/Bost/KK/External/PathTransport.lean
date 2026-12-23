module

public import Bost.KK.External.HomotopyTransport

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.External


variable {G A D B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {δ : IsometricAction ℂ G D} [δ.StronglyContinuous]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (e : IsometricStarAlgebraEquiv ℂ B C) (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = γ g (e.toLinearIsometryEquiv b))
  (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a))

variable {p : ContinuousKasparovCycle α (sectionAction (J := I) β)} {c : ContinuousKasparovCycle α β} {t : I}

def transportEvaluation (f : KasparovFiberEvaluation p.toKasparovCycle t c.toKasparovCycle) : KasparovFiberEvaluation
    (transportCycle p (pathIso e) (pathIso_equivariant e he) φ hφ).toKasparovCycle t
    (transportCycle c e he φ hφ).toKasparovCycle where
  map := f.map
  dense := f.dense
  right x b := f.right x ((pathIso e).toLinearIsometryEquiv.symm b)
  inner x y := congrArg e.toLinearIsometryEquiv (f.inner x y)
  action := f.action
  grading := f.grading
  representation a := f.representation (φ a)
  operator := f.operator

def transportHomotopy {d : ContinuousKasparovCycle α β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (transportCycle c e he φ hφ) (transportCycle d e he φ hφ) where
  pathCycle := transportCycle h.pathCycle (pathIso e) (pathIso_equivariant e he) φ hφ
  start := transportEvaluation e he φ hφ h.start
  finish := transportEvaluation e he φ hφ h.finish

end Bost.KK.External

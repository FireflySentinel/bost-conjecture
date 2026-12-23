module

public import Bost.Almost.GradedDiagonalNullBase

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.LocallyCompact OAI.WeakPureInfiniteness
open TopologicalSpace MeasureTheory MeasureTheory.Measure CategoryTheory.Limits
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac

variable {G X B D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D] [SeparableSpace B] [SeparableSpace D]
  (α : IsometricAction ℂ G B) [α.PreservesStar] [α.StronglyContinuous]
  (T : SectionTransport G X D) (γ : D →⋆ₙₐ[ℂ] D) (hγ : Function.Involutive γ)
  (hComm : ∀ g x d, γ (T.transport g x d) = T.transport g x (γ d))
  (K : Subgroup G) (e : (G ⧸ K) ≃ₜ X) (he : ∀ (g : G) (q : G ⧸ K), e (g • q) = g • e q)

local notation "β" => α.pullbackGroup K.subtype
attribute [local instance] gradedDiagonalRestrictionStar gradedDiagonalRestrictionContinuous

local notation "ν" => T.stabilizerAction K e he
local notation "R" => diagonalTensorTransport α T
local notation "C" => C₀(X,MinimalTensor B D)
local notation "Cκ" => diagonalTensorGrading α T γ hγ hComm

local notation "κ" => stabilizerCoefficientGrading T γ hγ hComm K e he

variable [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]
  (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

include μ P e he in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem diagonalGradedIdentity_null (h : IsZero (actionObject (β))) :
    ∃ c d : GradedKasparovCycle.{1,0,1,1} (Cκ) (Cκ),
      Nonempty (GradedHomomorphismIdentity (Cκ) c) ∧ Subsingleton d.E.hilbert.V ∧ GradedClassRel c d :=
  exists_gradedNull_of_coefficientTransport (diagonalSectionInducedEquiv α T K e he)
    (diagonalSectionInducedEquiv_equivariant α T K e he)
    (diagonalSectionInducedEquiv_grade α T γ hγ hComm K e he)
    (inducedGradedExterior K (ν) (κ) μ hK P (selfIdentityCycle (β)))
    (inducedGradedExterior K (ν) (κ) μ hK P (Bost.KK.Group.zeroCycleC (β) (β)))
    (inducedExteriorIdentity K (β) (ν) (κ) μ hK P)
    (inducedExteriorZero_subsingleton K (β) (ν) (κ) μ hK P)
    (inducedGradedIdentity_null K (β) (ν) (κ) μ hK P h)

end Bost.Lafforgue.Dirac

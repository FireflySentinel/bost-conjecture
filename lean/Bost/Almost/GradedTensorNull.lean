module

public import Bost.Almost.GradedCliffordCoefficients
public import Bost.Almost.GradedDiagonalNull

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.LocallyCompact Bost.Lafforgue.Dirac
open Bost.KK.External.GradedExterior OAI.WeakPureInfiniteness
open TopologicalSpace MeasureTheory MeasureTheory.Measure CategoryTheory.Limits
open scoped ZeroAtInfty

namespace Bost.Almost

variable {G X B N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [SeparableSpace B] [SeparableSpace N]
    (T : SectionTransport G X B)
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (θ : B →⋆ₙₐ[ℂ] B) (hθ : Function.Involutive θ)
    (hComm : ∀ g x b, θ (T.transport g x b) = T.transport g x (θ b))

local instance : T.action.PreservesStar := T.preservesStar
local notation "E" => constantDiagonalEquiv (X := X) (B := B) (N := N)
local notation "κCl" => transportCoefficientGrading T θ hθ hComm
local notation "κ₀" => leftCoefficientGrading ν (κ := κCl)
local notation "κ₁" => diagonalTensorGrading ν T θ hθ hComm

private def constantDiagonalInverse :
    IsometricStarAlgebraEquiv ℂ C₀(X,MinimalTensor N B) (MinimalTensor C₀(X,B) N) where
  toLinearIsometryEquiv := (E).toLinearIsometryEquiv.symm
  map_mul := map_mul (E).inverseHom
  map_star := map_star (E).inverseHom

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [SeparableSpace B] [SeparableSpace N] in
private theorem constantDiagonalInverse_equivariant (g : G) (r : C₀(X,MinimalTensor N B)) :
    (constantDiagonalInverse (X := X) (B := B) (N := N)).toLinearIsometryEquiv
      ((SectionTransport.action (diagonalTensorTransport ν T)) g r) =
    minimalAction T.action ν g ((constantDiagonalInverse (X := X) (B := B) (N := N)).toLinearIsometryEquiv r) :=
  (E).inverseHom_equivariant (constantDiagonalEquiv_equivariant T ν) g r

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [SeparableSpace B] [SeparableSpace N] in
private theorem constantDiagonalInverse_grade (r : C₀(X,MinimalTensor N B)) :
    (constantDiagonalInverse (X := X) (B := B) (N := N)).toLinearIsometryEquiv ((κ₁).grade r) =
      (κ₀).grade ((constantDiagonalInverse (X := X) (B := B) (N := N)).toLinearIsometryEquiv r) :=
  (E).inverseHom_grade (κ₀) (κ₁) (constantDiagonalEquiv_grade T ν θ hθ hComm) r

variable (K : Subgroup G) (q : (G ⧸ K) ≃ₜ X)
    (hq : ∀ (g : G) (x : G ⧸ K), q (g • x) = g • q x)
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]
    (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

local notation "S" => constantDiagonalInverse (X := X) (B := B) (N := N)

local instance constantRestrictionStar : (ν.pullbackGroup K.subtype).PreservesStar :=
  ⟨fun k a => IsometricAction.PreservesStar.map_star (α := ν) (k:G) a⟩
local instance constantRestrictionContinuous : (ν.pullbackGroup K.subtype).StronglyContinuous :=
  IsometricAction.StronglyContinuous.pullbackGroup inferInstance K.subtype continuous_subtype_val

include μ P q hq in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem constantGradedIdentity_null
    (h : IsZero (actionObject (ν.pullbackGroup K.subtype))) :
    ∃ c d : GradedKasparovCycle.{1,0,1,1} (κ₀) (κ₀),
      Nonempty (GradedHomomorphismIdentity (κ₀) c) ∧
      Subsingleton d.E.hilbert.V ∧ GradedClassRel c d := by
  obtain ⟨c,d,hc,hd,hr⟩ := diagonalGradedIdentity_null ν T θ hθ hComm K q hq μ hK P h
  let he := constantDiagonalInverse_equivariant T ν
  let hg := constantDiagonalInverse_grade T ν θ hθ hComm
  exact ⟨c.coefficientTransport (S) (S) he he hg hg,
    d.coefficientTransport (S) (S) he he hg hg,
    ⟨GradedHomomorphismIdentity.coefficientTransport (S) he hg c hc.some⟩,hd,
    GradedClassRel.coefficientTransport (S) (S) he he hg hg hr⟩

end Bost.Almost

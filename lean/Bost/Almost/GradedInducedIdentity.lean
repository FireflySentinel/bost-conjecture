module

public import Bost.Almost.GradedInducedIdentityExterior
public import Bost.Analytic.GradedHomomorphismIdentity
public import Bost.Almost.InducedDiagonalNull
public import Bost.KK.External.ExteriorHomomorphism

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac

section ExteriorIdentity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
  {B N : Type} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [SeparableSpace B] [SeparableSpace N]
  (β : IsometricAction ℂ K B) [β.PreservesStar] [β.StronglyContinuous]
  (ν : IsometricAction ℂ K N) [ν.PreservesStar] [ν.StronglyContinuous] (κ : CoefficientGrading ν)
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

local notation "c" => selfIdentityCycle β
local notation "p" => ContinuousKasparovCycle.exterior (c) ν
set_option quotPrecheck false in
local notation "e" => Linking.embedding (N := N) (c).E.hilbert
set_option quotPrecheck false in
local notation "o" => Linking.operatorEmbedding (N := N) (c).E.hilbert
set_option quotPrecheck false in
local notation "eqv" => Linking.equivariantEmbedding (N := N) (c).E
def selfIdentityCoordinate : (c).E.hilbert.V →L[ℂ] B := ContinuousLinearMap.id ℂ B

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
theorem selfIdentityCoordinate_surjective : Function.Surjective (selfIdentityCoordinate K β) :=
  Function.surjective_id

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
theorem selfIdentityCoordinate_inner (x y : (c).E.hilbert.V) :
    star (selfIdentityCoordinate K β x) * selfIdentityCoordinate K β y = (c).E.hilbert.inner x y := rfl

local notation "f" => selfIdentityCoordinate K β
local notation "hf" => selfIdentityCoordinate_surjective K β
local notation "hi" => selfIdentityCoordinate_inner K β
local notation "L" => TensorModel.standardTensorIso (e) (f) (hf) (hi)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exteriorIdentity_grade (x : (p).E.hilbert.V) :
    (L) ((exteriorTransport ν κ (c)).J x) = minimalTensorGrade κ B ((L) x) :=
  exterior_grade_standard (c) ν κ (f) (hf) (hi) x

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exteriorIdentity_grading : (p).grading = 1 :=
  exterior_grading_of_one (c) ν rfl

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exteriorIdentity_operator : (p).operator = 0 :=
  exterior_operator_of_zero (c) ν rfl

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
def inducedExteriorIdentity :
    GradedHomomorphismIdentity (inducedCoefficientGrading K (minimalCoefficientGrading κ β))
      (inducedGradedExterior K ν κ μ hK P (c)) := by
  exact gradedInducedIdentity K μ hK P (minimalCoefficientGrading κ β) (p) (exteriorTransport ν κ (c))
    (L) (exterior_standard_inner (c) ν (f) (hf) (hi)) (exterior_standard_right (c) ν (f) (hf) (hi))
    (exterior_standard_act (c) ν (f) (hf) (hi) (fun _ _ => rfl)) (exteriorIdentity_grade K β ν κ)
    (exterior_standard_representation (c) ν (f) (hf) (hi) (fun _ _ => rfl))
    (exteriorIdentity_grading K β ν) (exteriorIdentity_operator K β ν)

end ExteriorIdentity

section Zero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
  {B N : Type} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [SeparableSpace B] [SeparableSpace N]
  (β : IsometricAction ℂ K B) [β.PreservesStar] [β.StronglyContinuous]
  (ν : IsometricAction ℂ K N) [ν.PreservesStar] [ν.StronglyContinuous] (κ : CoefficientGrading ν)
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

local notation "c0" => Bost.KK.Group.zeroCycleC (𝕜 := ℂ) β β
local notation "p0" => ContinuousKasparovCycle.exterior (c0) ν
local notation "e0" => Linking.embedding (N := N) (Bost.KK.Group.zeroModule (𝕜 := ℂ) (B := B))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace K]
  [BorelSpace K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
private theorem exteriorZero_subsingleton : Subsingleton (p0).E.hilbert.V := by
  have : Subsingleton (Bost.KK.Group.zeroModule (𝕜 := ℂ) (B := B)).V := inferInstanceAs (Subsingleton PUnit)
  exact tensorHilbert_subsingleton (e0)

omit [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] in
theorem inducedExteriorZero_subsingleton :
    Subsingleton (inducedGradedExterior K ν κ μ hK P (c0)).E.hilbert.V := by
  exact ⟨fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => (exteriorZero_subsingleton K β ν).elim _ _)⟩

theorem inducedGradedIdentity_null
    (h : CategoryTheory.Limits.IsZero (actionObject β)) :
    GradedClassRel (inducedGradedExterior K ν κ μ hK P (selfIdentityCycle β))
      (inducedGradedExterior K ν κ μ hK P (c0)) := by
  have hz := (selfIdentityCycle_class β).trans ((CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mp h)
  exact inducedGradedExterior_classRel K ν κ μ hK P hz

end Zero

end Bost.Lafforgue.Dirac

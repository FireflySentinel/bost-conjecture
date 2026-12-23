module

public import Bost.LocallyCompact.HaarLinkingDescentOperator
public import OAI.Analysis.WeakInfiniteness.TensorFoundations

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => E.linkingModule
local notation "V" => E.hilbert.V
local notation "X" => E.NormContinuousEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "p₀" => CovariantRepresentation.representation (P) E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "S" => E.reducedCompactLinkingAlgebra μ
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ


def firstLinkingMultiplierHom : X →⋆ₙₐ[ℂ] Y where
  toFun T := E.firstLinkingMultiplier (E.normContinuousEndomorphism T) (E.normContinuousEndomorphism_continuous T)
  map_zero' := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    exact map_zero (E.hilbert.firstCornerOperatorCLM Q)
  map_add' T U := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    let L := E.hilbert.firstCornerOperatorCLM Q
    let T₀ : V →L[ℂ] V := (E.normContinuousEndomorphism T).val
    let U₀ : V →L[ℂ] V := (E.normContinuousEndomorphism U).val
    change L (T₀+U₀) = L T₀ + L U₀
    exact map_add L T₀ U₀
  map_smul' r T := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    let L := E.hilbert.firstCornerOperatorCLM Q
    let T₀ : V →L[ℂ] V := (E.normContinuousEndomorphism T).val
    change L (r • T₀) = r • L T₀
    exact map_smul L r T₀
  map_mul' T U := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    exact ContinuousLinearMap.ext (fun _ => rfl)
  map_star' T := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    let T₀ : E.hilbert.adjointable := E.normContinuousEndomorphism T
    change (E.firstLinkingOperator (star T₀)).val = (star (E.firstLinkingOperator T₀)).val
    exact (E.hilbert.firstCornerOperator_isAdjoint Q (E.hilbert.isAdjoint_star T₀)).unique
      ((D).hilbert.isAdjoint_star (E.firstLinkingOperator T₀))

theorem firstLinkingMultiplierHom_left (T : X) : E.linkingFirstMultiplier * E.firstLinkingMultiplierHom T = E.firstLinkingMultiplierHom T :=
  E.firstLinkingMultiplier_left (E.normContinuousEndomorphism T) (E.normContinuousEndomorphism_continuous T)

theorem firstLinkingMultiplierHom_right (T : X) : E.firstLinkingMultiplierHom T * E.linkingFirstMultiplier = E.firstLinkingMultiplierHom T :=
  E.firstLinkingMultiplier_right (E.normContinuousEndomorphism T) (E.normContinuousEndomorphism_continuous T)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem firstLinkingMultiplierHom_one : E.firstLinkingMultiplierHom (1 : X) = E.linkingFirstMultiplier := by
  apply (D).normContinuousEndomorphism_injective
  apply Subtype.ext
  exact ContinuousLinearMap.ext (fun _ => rfl)

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem firstLinkingMultiplierHom_equivariant (g : G) (T : X) :
    E.firstLinkingMultiplierHom (E.normContinuousEndomorphismAction g T) =
      (λ₁) g (E.firstLinkingMultiplierHom T) := by
  apply (D).normContinuousEndomorphism_injective
  exact (HilbertModule.translate_firstCornerAdjointable E (HilbertModule.standardEquivariant (β := β)) g
    (E.normContinuousEndomorphism T)).symm

def regularDiagonalStarHom : Y →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀) where
  __ := (P).representation
  map_star' T := (haarRegularCovariant_star_representation λ₁ μ (ρₙ) (hρ) (map_star (ρ)) T).symm

def regularFirstMultiplierHom : X →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀) :=
  (E.regularDiagonalStarHom μ).comp E.firstLinkingMultiplierHom

omit [InnerRegular μ] [SFinite μ] in
theorem regularFirstMultiplierHom_left (T : X) :
    (p₀) * E.regularFirstMultiplierHom μ T = E.regularFirstMultiplierHom μ T := by
  change (P).representation E.linkingFirstMultiplier * (P).representation (E.firstLinkingMultiplierHom T) =
    (P).representation (E.firstLinkingMultiplierHom T)
  rw [← map_mul, E.firstLinkingMultiplierHom_left]

theorem regularFirstMultiplierHom_mul_mem (T : X) (a : H₀ →L[ℂ] H₀) (ha : a ∈ S) :
    E.regularFirstMultiplierHom μ T * a ∈ S :=
  E.regularLinkingLeftMultiplier_mem μ (E.firstLinkingMultiplierHom T) ha

def haarAdjointableDescentHom :=
  leftMultiplierRepresentation (p₀) (q₀) (E.regularLinkingSecondProjection_star μ) S
    (E.isClosed_reducedCompactLinkingAlgebra μ) (E.regularFirstMultiplierHom μ)
    (E.regularFirstMultiplierHom_left μ) (E.regularFirstMultiplierHom_mul_mem μ)

omit [InnerRegular μ] [SFinite μ] in
theorem regularFirstMultiplierHom_one : E.regularFirstMultiplierHom μ (1 : X) = (p₀) := by
  change (P).representation (E.firstLinkingMultiplierHom (1 : X)) = (p₀)
  rw [E.firstLinkingMultiplierHom_one]

theorem haarAdjointableDescentHom_one : type_of% (
    leftMultiplierRepresentation_apply_eq_one (p₀) (q₀) (E.regularLinkingSecondProjection_star μ) S
      (E.isClosed_reducedCompactLinkingAlgebra μ) (E.regularFirstMultiplierHom μ)
      (E.regularFirstMultiplierHom_left μ) (E.regularFirstMultiplierHom_mul_mem μ) (1 : X)
      (E.regularFirstMultiplierHom_one μ)) :=
  leftMultiplierRepresentation_apply_eq_one (p₀) (q₀) (E.regularLinkingSecondProjection_star μ) S
    (E.isClosed_reducedCompactLinkingAlgebra μ) (E.regularFirstMultiplierHom μ)
    (E.regularFirstMultiplierHom_left μ) (E.regularFirstMultiplierHom_mul_mem μ) (1 : X)
    (E.regularFirstMultiplierHom_one μ)

end Bost.Analytic.EquivariantHilbertModule

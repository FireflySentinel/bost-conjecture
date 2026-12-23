module

public import Bost.LocallyCompact.HaarLinkingDescentOperator
public import Bost.LocallyCompact.EquivariantLinkingCompactCorner
public import Bost.LocallyCompact.CompactEndomorphismAction

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local notation "D" => E.linkingModule
local notation "V" => E.hilbert.V
local notation "X" => E.hilbert.adjointable
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))
local notation "J" => E.CompactEndomorphismAlgebra
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ι" => E.linkingModule.compactEndomorphismsInclusion


omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.PreservesStar]
    [β.StronglyContinuous] [E.StronglyContinuous] in
private theorem linkingFirstCorner_mul (T U : V →L[ℂ] V) :
    E.hilbert.firstCornerOperatorCLM Q (T*U) =
      E.hilbert.firstCornerOperatorCLM Q T * E.hilbert.firstCornerOperatorCLM Q U :=
  ContinuousLinearMap.ext fun _ => rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem firstLinkingMultiplier_mul_eq_compactUpper
    (T U : X) (hT : Continuous fun g : G => E.translate g T)
    (hU : Continuous fun g : G => E.translate g U) (k : J)
    (hk : (E.compactEndomorphism k).val = T.val*U.val) :
    E.firstLinkingMultiplier T hT * E.firstLinkingMultiplier U hU = (ι) (E.compactUpperCornerHom k) := by
  apply (D).normContinuousEndomorphism_injective
  apply Subtype.ext
  change E.hilbert.firstCornerOperatorCLM Q T.val * E.hilbert.firstCornerOperatorCLM Q U.val =
    E.hilbert.firstCornerOperatorCLM Q (E.compactEndomorphism k).val
  rw [hk, E.linkingFirstCorner_mul]

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem firstLinkingMultiplier_twistedCommutator_eq_compactUpper
    (T U : X) (hT : Continuous fun g : G => E.translate g T)
    (hU : Continuous fun g : G => E.translate g U) (g : G) (k : J)
    (hk : (E.compactEndomorphism k).val = T.val*U.val - U.val*E.translateMap g T.val) :
    E.firstLinkingMultiplier T hT * E.firstLinkingMultiplier U hU -
      E.firstLinkingMultiplier U hU * (λ₁) g (E.firstLinkingMultiplier T hT) =
        (ι) (E.compactUpperCornerHom k) := by
  apply (D).normContinuousEndomorphism_injective
  have h := (HilbertModule.translate_firstCornerAdjointable E
    (HilbertModule.standardEquivariant (β := β)) g T)
  change E.firstLinkingOperator T * E.firstLinkingOperator U -
    E.firstLinkingOperator U * (D).translate g (E.firstLinkingOperator T) = (D).compactEndomorphism (E.compactUpperCornerHom k)
  change (D).translate g (E.firstLinkingOperator T) = E.firstLinkingOperator (E.translate g T) at h
  rw [h]
  apply Subtype.ext
  change E.hilbert.firstCornerOperatorCLM Q T.val * E.hilbert.firstCornerOperatorCLM Q U.val -
    E.hilbert.firstCornerOperatorCLM Q U.val * E.hilbert.firstCornerOperatorCLM Q (E.translateMap g T.val) =
      E.hilbert.firstCornerOperatorCLM Q (E.compactEndomorphism k).val
  rw [hk,map_sub,E.linkingFirstCorner_mul,E.linkingFirstCorner_mul]

end Bost.Analytic.EquivariantHilbertModule

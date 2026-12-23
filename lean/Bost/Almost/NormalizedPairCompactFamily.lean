module

public import Bost.Almost.NormalizedPairDefect
public import Bost.Almost.NormalizedGraphPairCovariance

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (DL DR : NormalizedGraphData (E:=E) (G:=G))
  (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g ≤ r})
  (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

local notation "P" => normalizedInterpolationPair DL DR len hproper hD
local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "Q" t => hilbertPairWeight PL PR t

theorem normalizedAmbientOperator_compact (hCom : Commute PL PR) (S T : I → E →L[ℂ] E)
    (hSK : ∀ t, IsCompactOperator (S t)) (hTK : ∀ t, IsCompactOperator (T t))
    (hST : ∀ t, star (S t)*(Q t)=(Q t)*T t) (t : I) :
    (((Conj.map (S t) : Conj E →L[ℂ] Conj E),T t) : ((P).ambientPair t).Operator) ∈ ((P).ambientPair t).compactOperators := by
  have hp := hilbertPairWeight_nonneg PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg hCom t
  have hI := hilbertPairWeight_injective PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg DL.graphWeight_injective DR.graphWeight_injective t
  exact weightedHilbertOperator_compact (Q t) (hilbertPairWeight_norm PL PR t) hp hI (S t) (T t) (hSK t) (hTK t) (hST t)

theorem normalizedSectionOperator_compact (hCom : Commute PL PR)
    (S T : I → E →L[ℂ] E) (hS : Continuous S) (hT : Continuous T)
    (hSK : ∀ t, IsCompactOperator (S t)) (hTK : ∀ t, IsCompactOperator (T t))
    (hST : ∀ t, star (S t)*(Q t)=(Q t)*T t)
    (A : (P).fieldPair.toBanachPair.Operator)
    (hA : (P).fieldPair.Evaluates A (fun t => normalizedFiberOperator DL DR len hproper hD (S t) (T t) t)) :
    A ∈ (P).fieldPair.toBanachPair.compactOperators :=
  (P).sectionEvaluates_compact (fun t => (Conj.map (S t) : Conj E →L[ℂ] Conj E)) T
    (Conj.continuous_map_eq.comp hS) hT (normalizedPairing_continuous DL DR)
    (normalizedAmbientOperator_compact DL DR len hproper hD hCom S T hSK hTK hST) A hA

end Bost.Lafforgue.Dirac

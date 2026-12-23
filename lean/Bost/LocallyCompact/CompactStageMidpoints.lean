module

public import Bost.Analytic.FixedPointCircumcenter
public import Bost.LocallyCompact.CompactInductionInStages

@[expose] public section

namespace Bost.Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]

local notation "V" i => liftOpenSubgroup G (Subtype.val i)

theorem compactSubgroup_conjugateFactorization_of_midpoints
    (H : ∀ i : CompactOpenStage G, Subgroup (V i))
    (metric : ∀ i, MetricSpace ((V i) ⧸ H i))
    (complete : ∀ i, letI := metric i; CompleteSpace ((V i) ⧸ H i))
    (isometric : ∀ i, letI := metric i; IsIsometricSMul (V i) ((V i) ⧸ H i))
    (continuousOrbit : ∀ i, @Continuous (V i) ((V i) ⧸ H i) inferInstance
      (metric i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun g => g • (QuotientGroup.mk 1 : (V i) ⧸ H i)))
    (hM : ∀ i, letI := metric i; HasNonpositiveMidpoints ((V i) ⧸ H i))
    (J : Subgroup G) (hJ : IsCompact (J : Set G)) :
    ∃ (i : CompactOpenStage G) (g : V i) (q : J →* H i), Continuous q ∧
      ∀ j : J, (j : G) = (g : G) * ((q j : V i) : G) * (g : G)⁻¹ := by
  apply compactSubgroup_conjugateFactorization H _ J hJ
  intro i K hK
  letI := metric i
  letI := complete i
  letI := isometric i
  exact exists_fixedPoint_of_compactSubgroup_of_continuousOrbit (hM i) K hK (QuotientGroup.mk 1) (continuousOrbit i)

end Bost.Analytic

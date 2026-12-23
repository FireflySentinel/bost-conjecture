module

public import Bost.Almost.UntwistedDirac
public import Bost.Almost.CliffordRepresentation
public import Bost.Almost.DiracPhaseLocalized

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac MeasureTheory ContinuousLinearMap Filter Set
open scoped ENNReal ZeroAtInfty InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem res_mul_clifford_of_star (Y Y' : E →L[ℂ] E) (hStar : star Y' = Y)
    (h : IsCompactOperator (Y' * res hT)) : IsCompactOperator (res hT * Y) := by
  have h' := compact_star h
  rw [star_mul,(isSelfAdjoint_res hT).star_eq,hStar] at h'
  exact h'

variable {T₁ T₂ : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂)
  [FiniteDimensional ℂ (pker T₂)] (hgap : ‖res h₂-kernelProjection h₂‖ < 1)
  (Z : E →L[ℂ] E) (hDom : ∀ x ∈ T₁.domain, x ∈ T₂.domain)
  (hDiff : ∀ x ∈ T₁.domain, tot T₂ x=tot T₁ x+Z x) (Y : E →L[ℂ] E)

include hDom hDiff hgap in
theorem phase_sub_unweighted_mul_compact
    (hY₁ : IsCompactOperator (res h₁*Y)) (hY₂ : IsCompactOperator (res h₂*Y)) :
    IsCompactOperator ((phase h₂-btr h₁)*Y) := by
  have h := phase_sub_btr_mul_compact h₂ hgap Y hY₂
  have h' := btr_boundedPerturbation_mul_compact h₁ h₂ Z hDom
    (fun x hx => by rw [hDiff x hx]; abel) Y hY₁
  rw [show (phase h₂-btr h₁)*Y = (phase h₂-btr h₂)*Y+(btr h₂-btr h₁)*Y by rw [←add_mul,sub_add_sub_cancel]]
  exact h.add h'

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "CS" => C₀(V, CliffordFibre V)
local instance phaseConnectionExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance phaseConnectionInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance phaseConnectionComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance phaseConnectionFibre : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V
local instance phaseConnectionFibreNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance phaseConnectionSections : NonUnitalCStarAlgebra CS := inferInstance
local instance (priority := 2000) phaseConnectionSectionStar : Star CS :=
  @sectionStar V (CliffordFibre V) _ (@CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V))

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordSection_far (f : CS) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, ∀ x, R < ‖x‖ → ‖(f x).val‖ ≤ ε := by
  have h := Metric.tendsto_nhds.mp f.zero_at_infty' ε hε
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact h (0 : V)
  refine ⟨R,fun x hx => ?_⟩
  have hmem : x ∈ (Metric.closedBall (0:V) R)ᶜ := by
    rw [Set.mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le]
    exact hx
  have hh := hR hmem
  change Dist.dist (f x) 0 < ε at hh
  rw [dist_zero_right] at hh
  exact hh.le

theorem cliffordMultiply_res_unweighted_compact (f : CS) :
    IsCompactOperator (↑(C.cliffordMultiply f * Dirac.res (C.unweightedDirac_selfAdjoint hs)) : L2 → L2) :=
  C.hilbertPointField_unweightedGraphBounded_compact hs 0 (fun x => (f x).val)
    (continuous_subtype_val.comp f.continuous) (norm_nonneg f) (fun x => f.toBCF.norm_coe_le_norm x)
    (cliffordSection_far f) (Dirac.res (C.unweightedDirac_selfAdjoint hs)) 1
    (Dirac.res_mem (C.unweightedDirac_selfAdjoint hs))
    (fun x => (one_mul ‖x‖).symm ▸ Dirac.resFun_T_norm_le (C.unweightedDirac_selfAdjoint hs) x)

theorem cliffordMultiply_res_twisted_compact (f : CS) :
    IsCompactOperator (↑(C.cliffordMultiply f * Dirac.res (C.twistedDirac_selfAdjoint hs)) : L2 → L2) :=
  C.hilbertPointField_graphBounded_compact hs 0 (fun x => (f x).val)
    (continuous_subtype_val.comp f.continuous) (norm_nonneg f) (fun x => f.toBCF.norm_coe_le_norm x)
    (cliffordSection_far f) (Dirac.res (C.twistedDirac_selfAdjoint hs)) 1
    (Dirac.res_mem (C.twistedDirac_selfAdjoint hs))
    (fun x => (one_mul ‖x‖).symm ▸ Dirac.resFun_T_norm_le (C.twistedDirac_selfAdjoint hs) x)

theorem res_unweighted_cliffordMultiply_compact (f : CS) :
    IsCompactOperator (↑(Dirac.res (C.unweightedDirac_selfAdjoint hs) * C.cliffordMultiply f) : L2 → L2) :=
  @res_mul_clifford_of_star L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedDirac hs) (C.unweightedDirac_selfAdjoint hs)
    (C.cliffordMultiply f) (C.cliffordMultiply (star f))
    (by rw [C.cliffordMultiply_star]; congr 1; apply ZeroAtInftyContinuousMap.ext; intro x; exact star_star (f x)) (C.cliffordMultiply_res_unweighted_compact hs (star f))

theorem res_twisted_cliffordMultiply_compact (f : CS) :
    IsCompactOperator (↑(Dirac.res (C.twistedDirac_selfAdjoint hs) * C.cliffordMultiply f) : L2 → L2) :=
  @res_mul_clifford_of_star L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.twistedDirac hs) (C.twistedDirac_selfAdjoint hs)
    (C.cliffordMultiply f) (C.cliffordMultiply (star f))
    (by rw [C.cliffordMultiply_star]; congr 1; apply ZeroAtInftyContinuousMap.ext; intro x; exact star_star (f x)) (C.cliffordMultiply_res_twisted_compact hs (star f))

theorem phase_sub_unweighted_cliffordMultiply_compact (f : CS) :
    IsCompactOperator (↑((C.deRhamHilbertPhase hs-Dirac.btr (C.unweightedDirac_selfAdjoint hs)) *
      C.cliffordMultiply f) : L2 → L2) :=
  @phase_sub_unweighted_mul_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedDirac hs) (C.twistedDirac hs) (C.unweightedDirac_selfAdjoint hs)
    (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_kernel_finiteDimensional hs)
    (C.twistedDirac_gap hs) (C.unweightedDiracPerturbation (s:=s)+star (C.unweightedDiracPerturbation (s:=s)))
    (fun x hx => (C.unweightedDirac_to_twisted hs x hx).1)
    (fun x hx => ((C.unweightedDirac_to_twisted hs x hx).2).trans (add_assoc _ _ _))
    (C.cliffordMultiply f) (C.res_unweighted_cliffordMultiply_compact hs f)
    (C.res_twisted_cliffordMultiply_compact hs f)

end Bost.Lafforgue.Chart

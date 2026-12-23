module

public import Bost.Almost.InducedLocalizedDefect
public import Bost.Almost.InducedOperatorAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K]
    {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))
    (P : InducedCutoffPartition K μ hK)

set_option backward.isDefEq.respectTransparency false

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace ↥K] [BorelSpace ↥K] [β.PreservesStar] [E.StronglyContinuous] in
theorem inducedConjugate_norm_le (T : E.hilbert.V →L[ℂ] E.hilbert.V) (k : K) :
    ‖E.translateMap k T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (inducedConjugate_norm K E T k)

def inducedNormAverage (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) : E.hilbert.V →L[ℂ] E.hilbert.V :=
  inducedKernelIntegral K μ hK (fun k : K => fun r : ℝ => r • E.translateMap k T) P g 1

omit [β.PreservesStar] [E.StronglyContinuous] in
theorem inducedNormAverage_continuous (T : E.hilbert.V →L[ℂ] E.hilbert.V)
    (hT : Continuous fun k : K => E.translateMap k T) : Continuous (inducedNormAverage K E μ hK P T) := by
  have hc : Continuous fun z : K × ℝ => z.2 • E.translateMap z.1 T :=
    continuous_snd.smul (hT.comp continuous_fst)
  have hb (k : K) (r : ℝ) : ‖r • E.translateMap k T‖ ≤ ‖T‖ * ‖r‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (inducedConjugate_norm_le K E T k) (norm_nonneg _)
  exact (inducedKernelIntegral_continuous K μ hK _ hc ‖T‖ (norm_nonneg _) hb P).comp
    (continuous_id.prodMk continuous_const)

omit [β.PreservesStar] in
theorem inducedNormAverage_eq (T : E.hilbert.V →L[ℂ] E.hilbert.V)
    (hT : Continuous fun k : K => E.translateMap k T) (g : G) :
    inducedNormAverage K E μ hK P T g = inducedAverageCLM K E μ hK P T g := by
  let U (k : K) (r : ℝ) : E.hilbert.V →L[ℂ] E.hilbert.V := r • E.translateMap k T
  have hc : Continuous fun z : K × ℝ => U z.1 z.2 :=
    continuous_snd.smul (hT.comp continuous_fst)
  have h := inducedKernelIntegral_integrable (A := ℝ) (X := E.hilbert.V →L[ℂ] E.hilbert.V)
    K μ hK U hc P g 1
  apply ContinuousLinearMap.ext
  intro x
  change (∫ k : K, P.kernel g k • ((1:ℝ) • E.translateMap k T) ∂μ) x =
    ∫ k : K, P.kernel g k • E.translateMap k T x ∂μ
  simp only [U,one_smul] at h
  simp only [one_smul]
  rw [ContinuousLinearMap.integral_apply h]
  rfl

omit [β.PreservesStar] in
theorem inducedAverageCLM_normContinuous (T : E.hilbert.V →L[ℂ] E.hilbert.V)
    (hT : Continuous fun k : K => E.translateMap k T) :
    Continuous (inducedAverageCLM K E μ hK P T) :=
  (inducedNormAverage_continuous K E μ hK P T hT).congr (inducedNormAverage_eq K E μ hK P T hT)

end Bost.Lafforgue.Dirac

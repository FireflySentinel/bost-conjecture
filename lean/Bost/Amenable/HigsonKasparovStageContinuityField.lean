module

public import Bost.Amenable.HigsonKasparovStageBound
public import Bost.Amenable.HigsonKasparovStageCompact

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_stageEmbedding_elementary (g : C₀(ℝ,ℂ)) (T : SpinSpace P →L[ℂ] SpinSpace P)
    (hT : IsCompactOperator T) :
    Continuous fun a : Ioi (0:ℝ) =>
      stageEmbedding h P a (Bost.Analytic.scalarCoefficientSection g T) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  refine continuousAt_zeroAtInfty_of_eventually _ b fun ε hε => ?_
  have h₁ : (fun x => stageSpectral h P b (Bost.Analytic.scalarCoefficientSection g T) x)=
      elementaryOperator h P g T b := funext fun x => stageSpectral_elementary h P g T b x
  have hSc : Continuous (elementaryOperator h P g T b) := by
    rw [← h₁]
    exact map_continuous _
  have hSz : Tendsto (elementaryOperator h P g T b) (cocompact ℝ) (𝓝 0) := by
    rw [← h₁]
    exact ZeroAtInftyContinuousMapClass.zero_at_infty _
  have h₂ := eventually_norm_conj_sub_le (stageUnitary P) (continuous_stageUnitary P)
    (elementaryOperator h P g T) b (eventually_norm_elementaryOperator_sub h P g T hT b) hSc hSz
    (compact_elementaryOperator h P g T hT b) hε
  filter_upwards [h₂] with a ha x
  rw [stageEmbedding_apply,stageEmbedding_apply,stageSpectral_elementary,stageSpectral_elementary]
  exact ha x

end Bost.Amenable.HigsonKasparov

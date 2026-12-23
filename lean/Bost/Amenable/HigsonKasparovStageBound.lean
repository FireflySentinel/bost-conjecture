module

public import Bost.Amenable.HigsonKasparovStageEmbedding

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [TopologicalSpace.SeparableSpace H] in
theorem eventually_norm_elementaryOperator_sub (g : C₀(ℝ,ℂ)) (T : SpinSpace P →L[ℂ] SpinSpace P)
    (hT : IsCompactOperator T) (b : Ioi (0:ℝ)) :
    ∀ ε>0,∀ᶠ a in 𝓝 b,∀ x,‖elementaryOperator h P g T a x-elementaryOperator h P g T b x‖<ε := by
  intro ε hε
  have hG : Tendsto (fun a => ‖(normalData h P a).oddTransform.fieldHom g-
      (normalData h P b).oddTransform.fieldHom g‖) (𝓝 b) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((normalWeight h P).continuous_fieldHom_perturb (normalWeight_nonneg h P) g).tendsto b)
  have hR : Continuous fun a : Ioi (0:ℝ) => (fiberUnitary P a).conjStarAlgEquiv T :=
    continuous_conj_compact (fiberUnitary P) (continuous_fiberUnitary P) (fun _ => T)
      continuous_const fun _ => hT
  have h₁ := (hG.mul (hR.tendsto b).norm).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hR.tendsto b)).const_mul
      ‖(normalData h P b).oddTransform.fieldHom g‖)
  rw [zero_mul,mul_zero,add_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds hε)] with a ha x
  refine lt_of_le_of_lt ((norm_tensorOp_sub_le _ _ _ _).trans (add_le_add ?_ ?_)) ha
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact ((normalData h P a).oddTransform.fieldHom g-
      (normalData h P b).oddTransform.fieldHom g).toBCF.norm_coe_le_norm x
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact ((normalData h P b).oddTransform.fieldHom g).toBCF.norm_coe_le_norm x

end Bost.Amenable.HigsonKasparov

module

public import Bost.Amenable.HigsonKasparovStageContinuityField

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

theorem mem_closure_span_coefficient {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (K : Submodule ℂ B) (z : C₀(ℝ,B)) (hz : ∀ t,z t ∈ K) :
    z ∈ closure (Submodule.span ℂ {w : C₀(ℝ,B) | ∃ g : C₀(ℝ,ℂ),∃ T ∈ K,
      w=Bost.Analytic.scalarCoefficientSection g T} : Set C₀(ℝ,B)) := by
  let zK : C₀(ℝ,K) := ⟨⟨fun t => ⟨z t,hz t⟩,(map_continuous z).subtype_mk _⟩,by
    refine tendsto_subtype_rng.mpr ?_
    exact ZeroAtInftyContinuousMapClass.zero_at_infty z⟩
  let J (w : C₀(ℝ,K)) : C₀(ℝ,B) :=
    ⟨⟨fun t => (w t : B),continuous_subtype_val.comp (map_continuous w)⟩,
      (continuous_subtype_val.tendsto (0:K)).comp (ZeroAtInftyContinuousMapClass.zero_at_infty w)⟩
  have hJ : Continuous J := by
    have hadd (u v : C₀(ℝ,K)) : J (u+v)=J u+J v := ZeroAtInftyContinuousMap.ext fun _ => rfl
    refine AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' J hadd) 1 fun w => ?_
    change ‖J w‖ ≤ 1*‖w‖
    rw [one_mul,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=J w)]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
    change ‖(w t : K)‖ ≤ ‖w‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=w)]
    exact w.toBCF.norm_coe_le_norm t
  have hd := Bost.Analytic.denseRange_c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=K)
  have he : J zK=z := ZeroAtInftyContinuousMap.ext fun _ => rfl
  have h₁ : ∀ w ∈ range (Bost.Analytic.c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=K)),
      J w ∈ (Submodule.span ℂ {w : C₀(ℝ,B) | ∃ g : C₀(ℝ,ℂ),∃ T ∈ K,
        w=Bost.Analytic.scalarCoefficientSection g T}) := by
    rintro _ ⟨u,rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul g T =>
      rw [Bost.Analytic.c0CoefficientTensor_tmul]
      refine Submodule.subset_span ⟨g,T,T.property,ZeroAtInftyContinuousMap.ext fun _ => rfl⟩
    | add x y hx hy =>
      have h₂ : J (Bost.Analytic.c0CoefficientTensor (x+y))=
          J (Bost.Analytic.c0CoefficientTensor x)+J (Bost.Analytic.c0CoefficientTensor y) := by
        rw [map_add]
        exact ZeroAtInftyContinuousMap.ext fun _ => rfl
      rw [h₂]
      exact Submodule.add_mem _ hx hy
  have h₂ := map_mem_closure hJ (hd zK) h₁
  rwa [he] at h₂

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_stageEmbedding (z : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P))
    (hz : ∀ t,IsCompactOperator (z t)) :
    Continuous fun a : Ioi (0:ℝ) => stageEmbedding h P a z := by
  let Q (w : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P)) : Prop :=
    Continuous fun a : Ioi (0:ℝ) => stageEmbedding h P a w
  have hc : IsClosed {w : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P) | Q w} := by
    refine isClosed_of_closure_subset fun w hw => ?_
    refine continuous_iff_continuousAt.mpr fun b => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨w',hw',hd⟩ := Metric.mem_closure_iff.mp hw (ε/3) (by positivity)
    have hle (a : Ioi (0:ℝ)) : dist (stageEmbedding h P a w) (stageEmbedding h P a w')<ε/3 := by
      rw [dist_eq_norm,← map_sub]
      refine lt_of_le_of_lt (norm_stageEmbedding_le h P a _) ?_
      exact (dist_eq_norm w w').symm.trans_lt hd
    filter_upwards [Metric.tendsto_nhds.mp (Continuous.tendsto hw' b) (ε/3) (by positivity)]
      with a ha
    have h₁ := dist_triangle4 (stageEmbedding h P a w) (stageEmbedding h P a w')
      (stageEmbedding h P b w') (stageEmbedding h P b w)
    have h₂ := hle b
    rw [dist_comm] at h₂
    linarith [hle a]
  have hspan : (Submodule.span ℂ {w : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P) | ∃ g : C₀(ℝ,ℂ),
      ∃ T ∈ compactOperator (RingHom.id ℂ) (SpinSpace P) (SpinSpace P),
      w=Bost.Analytic.scalarCoefficientSection g T} :
        Set C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P)) ⊆ {w | Q w} := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g,T,hT,rfl⟩ := hw
      exact continuous_stageEmbedding_elementary h P g T hT
    | zero =>
      change Continuous fun a : Ioi (0:ℝ) => stageEmbedding h P a 0
      simp only [map_zero]
      exact continuous_const
    | add u v _ _ hu hv =>
      change Continuous fun a : Ioi (0:ℝ) => stageEmbedding h P a (u+v)
      simp only [map_add]
      exact Continuous.add hu hv
    | smul c u _ hu =>
      change Continuous fun a : Ioi (0:ℝ) => stageEmbedding h P a (c • u)
      simp only [map_smul]
      exact Continuous.const_smul hu c
  exact hc.closure_subset_iff.mpr hspan
    (mem_closure_span_coefficient (compactOperator (RingHom.id ℂ) (SpinSpace P) (SpinSpace P)) z hz)

end Bost.Amenable.HigsonKasparov

module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import Bost.Amenable.HigsonKasparovDeformationTensorSection

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

theorem sectionTensor_elementary (f g : C₀(V,ℂ)) (h i : C₀(W,ℂ)) :
    sectionTensor e (elementarySection f g) (elementarySection h i)=
      elementarySection (c0Tensor e f h) (c0Tensor e g i) := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change (f (e z.1).fst*g (e z.2).fst)*(h (e z.1).snd*i (e z.2).snd)=
      (f (e z.1).fst*h (e z.1).snd)*(g (e z.2).fst*i (e z.2).snd)
    ring
  · apply BoundedContinuousFunction.ext
    intro t
    change operatorTensor e (quantizeElementary f g t) (quantizeElementary h i t)=
      quantizeElementary (c0Tensor e f h) (c0Tensor e g i) t
    exact operatorTensor_quantize e f g h i t

theorem sectionTensor_zero_left (y : Section W) : sectionTensor e (0 : Section V) y=0 := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change 0*y.1 ((e z.1).snd,(e z.2).snd)=0
    exact zero_mul _
  · apply BoundedContinuousFunction.ext
    intro t
    exact map_zero ((operatorTensorCLM e).flip (y.2 t))

theorem sectionTensor_zero_right (x : Section V) : sectionTensor e x (0 : Section W)=0 := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change x.1 ((e z.1).fst,(e z.2).fst)*0=0
    exact mul_zero _
  · apply BoundedContinuousFunction.ext
    intro t
    exact map_zero (operatorTensorCLM e (x.2 t))

theorem sectionTensor_span {x : Section V} {y : Section W} (hx : x ∈ elementarySpan)
    (hy : y ∈ elementarySpan) : sectionTensor e x y ∈ elementarySpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨h,i⟩,rfl⟩ := hy
      change sectionTensor e (elementarySection f g) (elementarySection h i) ∈ elementarySpan
      rw [sectionTensor_elementary e]
      exact elementary_mem_span _ _
    | zero =>
      rw [sectionTensor_zero_right e]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [sectionTensor_add_right e]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [sectionTensor_smul_right e]
      exact Submodule.smul_mem _ c hy
  | zero =>
    rw [sectionTensor_zero_left e]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [sectionTensor_add_left e]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [sectionTensor_smul_left e]
    exact Submodule.smul_mem _ c hx

theorem elementarySpan_compact {x : Section V} (hx : x ∈ elementarySpan) (a : Time) :
    IsCompactOperator (x.2 a) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hz
    exact (mem_deformationCore_iff.mp (elementary_in_core f g)).2 a
  | zero => exact isCompactOperator_zero
  | add y z _ _ hy hz => exact hy.add hz
  | smul c y _ hy => exact hy.smul c

end Bost.Amenable.HigsonKasparov.Deformation

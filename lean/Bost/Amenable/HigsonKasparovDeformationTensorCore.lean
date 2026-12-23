module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import Bost.Amenable.HigsonKasparovDeformationTensorSpan

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

theorem sectionTensor_vanishing_left {x : Section V} {y : Section W} (hx : x ∈ vanishingSections)
    (hxc : ∀ a : Time, IsCompactOperator (x.2 a)) (hyc : ∀ a : Time, IsCompactOperator (y.2 a)) :
    sectionTensor e x y ∈ deformationAlgebra := by
  refine vanishing_in_deformation _ ⟨?_,?_⟩ fun a => isCompactOperator_operatorTensor e (hxc a) (hyc a)
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change x.1 ((e z.1).fst,(e z.2).fst)*y.1 ((e z.1).snd,(e z.2).snd)=0
    rw [hx.1]
    exact zero_mul _
  · change Tendsto (fun a => operatorTensor e (x.2 a) (y.2 a)) zeroFilter (𝓝 0)
    refine squeeze_zero_norm (a:=fun a => ‖x.2 a‖*‖y.2‖) (fun a => ?_) ?_
    · exact (norm_operatorTensor_le e _ _).trans
        (mul_le_mul_of_nonneg_left (y.2.norm_coe_le_norm _) (norm_nonneg _))
    · simpa only [norm_zero,zero_mul] using hx.2.norm.mul_const ‖y.2‖

theorem sectionTensor_vanishing_right {x : Section V} {y : Section W} (hy : y ∈ vanishingSections)
    (hxc : ∀ a : Time, IsCompactOperator (x.2 a)) (hyc : ∀ a : Time, IsCompactOperator (y.2 a)) :
    sectionTensor e x y ∈ deformationAlgebra := by
  refine vanishing_in_deformation _ ⟨?_,?_⟩ fun a => isCompactOperator_operatorTensor e (hxc a) (hyc a)
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change x.1 ((e z.1).fst,(e z.2).fst)*y.1 ((e z.1).snd,(e z.2).snd)=0
    rw [hy.1]
    exact mul_zero _
  · change Tendsto (fun a => operatorTensor e (x.2 a) (y.2 a)) zeroFilter (𝓝 0)
    refine squeeze_zero_norm (a:=fun a => ‖x.2‖*‖y.2 a‖) (fun a => ?_) ?_
    · exact (norm_operatorTensor_le e _ _).trans
        (mul_le_mul_of_nonneg_right (x.2.norm_coe_le_norm _) (norm_nonneg _))
    · simpa only [norm_zero,mul_zero] using hy.2.norm.const_mul ‖x.2‖

theorem sectionTensor_core {x : Section V} {y : Section W} (hx : x ∈ deformationCore)
    (hy : y ∈ deformationCore) : sectionTensor e x y ∈ deformationAlgebra := by
  obtain ⟨hxm,hxc⟩ := mem_deformationCore_iff.mp hx
  obtain ⟨hym,hyc⟩ := mem_deformationCore_iff.mp hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hxm
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hym
  have hvc (a : Time) : IsCompactOperator (v.2 a) := by
    have h : v.2 a=(u+v).2 a-u.2 a := (add_sub_cancel_left (u.2 a) (v.2 a)).symm
    rw [h]
    exact (hxc a).sub (elementarySpan_compact hu a)
  have hqc (a : Time) : IsCompactOperator (q.2 a) := by
    have h : q.2 a=(p+q).2 a-p.2 a := (add_sub_cancel_left (p.2 a) (q.2 a)).symm
    rw [h]
    exact (hyc a).sub (elementarySpan_compact hp a)
  have hup : sectionTensor e u p ∈ deformationAlgebra :=
    have h := sectionTensor_span e hu hp
    subset_closure (mem_deformationCore_iff.mpr ⟨span_le_core h,elementarySpan_compact h⟩)
  rw [sectionTensor_add_left e,sectionTensor_add_right e,sectionTensor_add_right e]
  exact add_mem (add_mem hup (sectionTensor_vanishing_right e hq (elementarySpan_compact hu) hqc))
    (add_mem (sectionTensor_vanishing_left e hv hvc (elementarySpan_compact hp))
      (sectionTensor_vanishing_left e hv hvc hqc))

end Bost.Amenable.HigsonKasparov.Deformation

module

public import Bost.Almost.HodgePairWeights

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "K'" => differentialKernelProjection (adjointDifferentialClosed hd)
local notation "P" => kernelProjection hT
local notation "F" => phase hT

include hc hd hsq in
theorem differentialKernelProjection_dual_sum : K+K'=1+P := by
  have h := differentialKernelComplements_orthogonal hc hd hsq
  rw [sub_mul,one_mul,mul_sub,mul_one,differentialKernelProjections_mul hc hd hsq hT] at h
  calc _ = 1+P-(1-K'-(K-P)) := by abel
       _ = _ := by rw [h,sub_zero]

theorem kernelProjection_mul_phase_zero : P*F=0 := by
  unfold phase
  rw [← mul_assoc,kernelProjection_mul_btr,zero_mul]

include hc hd hsq in
theorem phase_dual_differential_adjoint : star (F*(1-K'))=F*(1-K) := by
  have hC := phase_intertwine_differentialKernel hc hsq hd hT
  have h0 := kernelProjection_mul_phase_zero hT
  have hsum := differentialKernelProjection_dual_sum hc hd hsq hT
  have h' : 1-K'=K-P := by
    calc _ = K-(K+K')+1 := by abel
         _ = _ := by rw [hsum]; abel
  rw [star_mul,star_sub,star_one,(differentialKernelProjection_selfAdjoint (adjointDifferentialClosed hd)).star_eq,(phase_isSelfAdjoint hT).star_eq,h',sub_mul,h0,sub_zero]
  rw [mul_sub,mul_one,hC,sub_mul,one_mul]
  abel

include hc hd hsq in
theorem phase_dual_contraction_adjoint : star (F*K')=F*K := by
  have h := phase_dual_differential_adjoint hc hd hsq hT
  rw [mul_sub,mul_one,star_sub,(phase_isSelfAdjoint hT).star_eq,mul_sub,mul_one] at h
  exact sub_right_inj.mp h

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.DiracHodgeGraph

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "P" => kernelProjection hT

omit hd hsq in
theorem differentialKernelProjection_nonneg : 0 ≤ K := by
  have he : star K*K=K := by rw [(differentialKernelProjection_selfAdjoint hc).star_eq,differentialKernelProjection_sq]
  rw [← he]
  exact star_mul_self_nonneg K

omit hd hsq in
theorem differentialKernelComplement_nonneg : 0 ≤ 1-K := by
  have he : star (1-K)*(1-K)=1-K := by
    rw [star_sub,star_one,(differentialKernelProjection_selfAdjoint hc).star_eq,mul_sub,sub_mul,sub_mul,one_mul,mul_one,one_mul,differentialKernelProjection_sq,sub_self,sub_zero]
  rw [← he]
  exact star_mul_self_nonneg (1-K)

include hd hsq in
theorem kernelProjection_mul_differentialKernel : P*K=P := by
  have he : K*P=P := by
    let : CompleteSpace (pker (d+d†)) := (isClosed_pker hT.isClosed).completeSpace_coe
    apply ContinuousLinearMap.ext
    intro x
    apply differentialKernelProjection_on hc
    have h : P x ∈ pker (d+d†) := (pker (d+d†)).starProjection_apply_mem x
    rw [pker_add_adjoint hd hsq] at h
    exact h.1
  have hh := congrArg star he
  simpa only [star_mul,(kernelProjection_isSelfAdjoint hT).star_eq,(differentialKernelProjection_selfAdjoint hc).star_eq] using hh

include hd hsq in
theorem phase_square_mul_differentialComplement (hgap : ‖res hT-P‖ < 1) : phase hT*phase hT*(1-K)=1-K := by
  rw [phase_square hT hgap,sub_mul,one_mul,mul_sub,mul_one,kernelProjection_mul_differentialKernel hc hd hsq hT,sub_self,sub_zero]

include hd hsq in
theorem hodgeGraphWeight_nonneg : 0 ≤ hodgeGraphWeight hc hT := by
  have hW := phaseGraphWeight_commute_differentialKernel hc hsq hd hT
  have hWA : Commute (phaseGraphWeight hT) (1-K) := (Commute.one_right _).sub_right hW
  exact add_nonneg (differentialKernelProjection_nonneg hc)
    (hWA.mul_nonneg (phaseGraphWeight_nonneg hT) (differentialKernelComplement_nonneg hc))

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.HodgeDifferentialPair
public import Bost.Almost.HodgeGraphDifferential

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "K'" => differentialKernelProjection (adjointDifferentialClosed hd)
local notation "W" => phaseGraphWeight hT
local notation "P" => kernelProjection hT
local notation "F" => phase hT
local notation "D" => hodgeGraphDifferential hc hT
local notation "J" => hodgeGraphContraction hc hT
local notation "PL" => (K'+W*(1-K'))
local notation "PR" => (K+W*(1-K))
local notation "Q" t => hilbertPairWeight PL PR t

include hc hd hsq in
theorem hodgePairWeight_commute_kernel : Commute (hodgePairWeight hT) K := by
  have hk : P*K=P := kernelProjection_mul_differentialKernel hc hd hsq hT
  have hk' := congrArg star hk
  rw [star_mul,(differentialKernelProjection_selfAdjoint hc).star_eq,(kernelProjection_isSelfAdjoint hT).star_eq] at hk'
  have hP : Commute P K := hk.trans hk'.symm
  have hW := phaseGraphWeight_commute_differentialKernel hc hsq hd hT
  change Commute (P+W*(1-P)) K
  exact hP.add_left (hW.mul_left ((Commute.one_left K).sub_left hP))

include hc hd hsq in
theorem hodgePairWeight_commute_differential (t : I) : Commute (Q t) D := by
  have hF := hodgePairWeight_norm_commute hc hd hsq hT F (hodgePairWeight_commute_phase hT) t
  have hK := hodgePairWeight_norm_commute hc hd hsq hT K (hodgePairWeight_commute_kernel hc hd hsq hT) t
  exact hF.mul_right ((Commute.one_right _).sub_right hK)

include hc hd hsq in
theorem hodgePairWeight_commute_contraction (t : I) : Commute (Q t) J :=
  (hodgePairWeight_norm_commute hc hd hsq hT F (hodgePairWeight_commute_phase hT) t).mul_right
    (hodgePairWeight_norm_commute hc hd hsq hT K (hodgePairWeight_commute_kernel hc hd hsq hT) t)

include hc hd hsq in
theorem hodgeDifferential_pair (t : I) : star (F*(1-K'))*(Q t)=(Q t)*D := by
  rw [phase_dual_differential_adjoint hc hd hsq hT]
  exact (hodgePairWeight_commute_differential hc hd hsq hT t).eq.symm

include hc hd hsq in
theorem hodgeContraction_pair (t : I) : star (F*K')*(Q t)=(Q t)*J := by
  rw [phase_dual_contraction_adjoint hc hd hsq hT]
  exact (hodgePairWeight_commute_contraction hc hd hsq hT t).eq.symm

include hc hd hsq in
theorem hodgeContraction_triple (hgap : ‖res hT-P‖<1) : J*D*J=J := by
  have h₁ := hodgeGraphContraction_identity hc hd hsq hT hgap
  have h₂ := hodgeGraphContraction_sq hc hd hsq hT
  have h₃ : P*J=0 := by change P*(F*K)=0; rw [← mul_assoc,kernelProjection_mul_phase_zero hT,zero_mul]
  calc
    _ = (D*J+J*D)*J-D*(J*J) := by noncomm_ring
    _ = J := by rw [h₁,h₂,mul_zero,sub_mul,one_mul,h₃,sub_zero,sub_zero]

end Bost.Lafforgue.Dirac

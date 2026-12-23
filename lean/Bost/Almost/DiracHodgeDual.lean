module

public import Bost.Almost.HodgeGraphDifferential
public import Bost.Almost.GraphInterpolationWeight

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

include hc hd in
theorem partial_adjoint_adjoint_eq : (d†)†=d := by
  have hd' := adjoint_dense hc hd
  have hle : d ≤ (d†)† := (adjoint_isFormalAdjoint hd).le_adjoint hd'
  apply LinearPMap.eq_of_eq_graph
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz₁,hz₂⟩ := ((d†)†).mem_graph_iff.mp hp
    obtain ⟨hz,hz'⟩ := mem_domain_of_mem_adjoint_adjoint hc hd z
    exact d.mem_graph_iff.mpr ⟨⟨z,hz⟩,hz₁,hz'.trans hz₂⟩
  · intro hp
    obtain ⟨z,hz₁,hz₂⟩ := d.mem_graph_iff.mp hp
    let w : ((d†)†).domain := ⟨z,hle.1 z.property⟩
    exact ((d†)†).mem_graph_iff.mpr ⟨w,hz₁,(hle.2 (x := z) (y := w) rfl).symm.trans hz₂⟩

include hc hd in
theorem dualDirac_eq : d†+(d†)†=d+d† := by rw [partial_adjoint_adjoint_eq hc hd,add_comm]

include hd in
theorem adjointDifferentialClosed : d†.IsClosed := adjoint_isClosed hd

local notation "K" => differentialKernelProjection hc
local notation "K'" => differentialKernelProjection (adjointDifferentialClosed hd)
local notation "P" => kernelProjection hT
local notation "A" => (1-K)
local notation "B" => (1-K')
local notation "W" => phaseGraphWeight hT

include hc hd hsq in
theorem differentialKernelComplements_orthogonal : A*B=0 := by
  apply ContinuousLinearMap.ext
  intro x
  have h := differentialKernelProjection_orthogonal (adjointDifferentialClosed hd) x
  have hk := mem_pker.mpr (orthogonal_pker_adjoint_le hc hd hsq (B x) h)
  have he := differentialKernelProjection_on hc hk
  change B x-K (B x)=0
  rw [he,sub_self]

include hc hd hsq in
theorem differentialKernelComplements_commute : Commute A B := by
  have h := differentialKernelComplements_orthogonal hc hd hsq
  have hh := congrArg star h
  rw [star_mul,star_sub,star_sub,(differentialKernelProjection_selfAdjoint hc).star_eq,
    (differentialKernelProjection_selfAdjoint (adjointDifferentialClosed hd)).star_eq,star_zero] at hh
  rw [star_one] at hh
  exact h.trans hh.symm

include hc hd hsq in
theorem differentialKernelProjections_mul : K*K'=P := by
  let : CompleteSpace (pker (d+d†)) := (isClosed_pker hT.isClosed).completeSpace_coe
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  let : CompleteSpace (pker (d†)) := (isClosed_pker (adjointDifferentialClosed hd)).completeSpace_coe
  have hC : Commute K K' := by
    have h := differentialKernelComplements_commute hc hd hsq
    have h' := (Commute.one_left (1-B)).sub_left ((Commute.one_right A).sub_right h)
    simpa only [sub_sub_cancel] using h'
  apply ContinuousLinearMap.ext
  intro x
  change (pker d).starProjection ((pker (d†)).starProjection x)=(pker (d+d†)).starProjection x
  symm
  apply (pker (d+d†)).eq_starProjection_of_mem_of_inner_eq_zero
  · change K (K' x) ∈ pker (d+d†)
    rw [pker_add_adjoint hd hsq]
    refine ⟨differentialKernelProjection_mem hc _,?_⟩
    have he : K (K' x)=K' (K x) := congrArg (fun T : E →L[ℂ] E => T x) hC.eq
    rw [he]
    exact differentialKernelProjection_mem (adjointDifferentialClosed hd) _
  · intro y hy
    have hy' := hy
    rw [pker_add_adjoint hd hsq] at hy'
    change ⟪x-K (K' x),y⟫_ℂ=0
    rw [inner_sub_left,sa_inner' (differentialKernelProjection_selfAdjoint hc),differentialKernelProjection_on hc hy'.1,
      sa_inner' (differentialKernelProjection_selfAdjoint (adjointDifferentialClosed hd)),differentialKernelProjection_on _ hy'.2,sub_self]

include hc hd hsq in
theorem phaseGraphWeight_commute_dualKernel : Commute W K' := by
  let hT' : IsSelfAdjoint (d†+(d†)†) := (dualDirac_eq hc hd).symm ▸ hT
  have h := phaseGraphWeight_commute_differentialKernel (adjointDifferentialClosed hd) (adjoint_sq hd hsq)
    (adjoint_dense hc hd) hT'
  simpa only [dualDirac_eq hc hd] using h

include hc hd hsq in
theorem hodgeGraphWeights_product :
    (K'+W*B)*(K+W*A)=P+W*(1-P) := by
  have hK := phaseGraphWeight_commute_differentialKernel hc hsq hd hT
  have hK' := phaseGraphWeight_commute_dualKernel hc hd hsq hT
  have hC : K'*K=P := by
    have h := congrArg star (differentialKernelProjections_mul hc hd hsq hT)
    simpa only [star_mul,(differentialKernelProjection_selfAdjoint hc).star_eq,
      (differentialKernelProjection_selfAdjoint (adjointDifferentialClosed hd)).star_eq,(kernelProjection_isSelfAdjoint hT).star_eq] using h
  have hBA : B*A=0 := by
    rw [← (differentialKernelComplements_commute hc hd hsq).eq,differentialKernelComplements_orthogonal hc hd hsq]
  have hKA : K'*A=A := by rw [show K'=1-B by abel,sub_mul,one_mul,hBA,sub_zero]
  have hBK : B*K=B := by rw [show K=1-A by abel,mul_sub,mul_one,hBA,sub_zero]
  have hsum : A+B=1-P := by
    have h := hBA
    rw [sub_mul,one_mul,mul_sub,mul_one,hC] at h
    calc
      A+B = (1-P)+(1-K-(K'-P)) := by abel
      _ = _ := by rw [h,add_zero]
  have hWB : Commute W B := (Commute.one_right W).sub_right hK'
  calc
    _ = K'*K+K'*W*A+W*B*K+W*B*W*A := by noncomm_ring
    _ = P+W*A+W*B+0 := by
      rw [hC,← hK'.eq,mul_assoc W K' A,hKA,mul_assoc W B K,hBK,mul_assoc W B W, ← hWB.eq,
        ← mul_assoc W W B,mul_assoc (W*W) B A,hBA,mul_zero]
    _ = _ := by rw [add_zero,add_assoc,← mul_add,hsum]

end Bost.Lafforgue.Dirac

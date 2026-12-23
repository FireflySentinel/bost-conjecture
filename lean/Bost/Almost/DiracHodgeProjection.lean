module

public import Bost.Almost.DiracGraphParam

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed)

abbrev differentialKernelProjection : E →L[ℂ] E := by
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  exact (pker d).starProjection

local notation "K" => differentialKernelProjection hc

theorem differentialKernelProjection_mem (x : E) : K x ∈ pker d := by
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  exact (pker d).starProjection_apply_mem x

theorem differentialKernelProjection_on {x : E} (hx : x ∈ pker d) : K x=x := by
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hx

theorem differentialKernelProjection_sq : K*K=K := by
  apply ContinuousLinearMap.ext
  intro x
  exact differentialKernelProjection_on hc (differentialKernelProjection_mem hc x)

theorem differentialKernelProjection_selfAdjoint : IsSelfAdjoint K := by
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  exact isSelfAdjoint_starProjection (pker d)

theorem differentialKernelProjection_orthogonal (x : E) : (1-K) x ∈ (pker d)ᗮ := by
  let : CompleteSpace (pker d) := (isClosed_pker hc).completeSpace_coe
  change x-(pker d).starProjection x ∈ (pker d)ᗮ
  exact Submodule.sub_starProjection_mem_orthogonal x

variable (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)

include hsq in
theorem differentialKernelProjection_image (x y : E) (h : (x,y) ∈ d.graph) : K y=y := by
  apply differentialKernelProjection_on hc
  obtain ⟨z,_,hz⟩ := d.mem_graph_iff.mp h
  change d z = y at hz
  rw [← hz]
  exact mem_pker.mpr (hsq z)

def differentialReflection : E →L[ℂ] E := K+K-1

theorem differentialReflection_selfAdjoint : IsSelfAdjoint (differentialReflection hc) :=
  ((differentialKernelProjection_selfAdjoint hc).add (differentialKernelProjection_selfAdjoint hc)).sub (IsSelfAdjoint.one _)

include hsq in
theorem differentialReflection_graph (x y : E) (h : (x,y) ∈ d.graph) :
    (differentialReflection hc x,-differentialReflection hc y) ∈ d.graph := by
  obtain ⟨hx,hx₀⟩ := mem_pker.mp (differentialKernelProjection_mem hc x)
  have hK : (K x,(0:E)) ∈ d.graph := by rw [← hx₀]; exact d.mem_graph ⟨K x,hx⟩
  have h₁ := d.graph.sub_mem (d.graph.add_mem hK hK) h
  have hy := differentialKernelProjection_image hc hsq x y h
  change (K x+K x-x,-(K y+K y-y)) ∈ d.graph
  rw [hy,add_sub_cancel_right]
  simpa only [Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,zero_sub] using h₁

variable (hd : Dense (d.domain : Set E)) (hT : IsSelfAdjoint (d+d†))

include hsq hd in
theorem differentialReflection_dirac (x : E) (hx : x ∈ (d+d†).domain) :
    differentialReflection hc x ∈ (d+d†).domain ∧
      tot (d+d†) (differentialReflection hc x) = -differentialReflection hc (tot (d+d†) x) :=
  addAdjoint_anticommute hd _ (differentialReflection_selfAdjoint hc) (differentialReflection_graph hc hsq) x hx

omit [CompleteSpace E] in
private theorem commute_kernel_of_reflection {A B : E →L[ℂ] E} (h : Commute A (B+B-1)) : Commute A B := by
  have he : A*B+A*B = B*A+B*A := by
    have h' := h.eq
    rw [mul_sub,mul_add,sub_mul,add_mul,mul_one,one_mul] at h'
    exact sub_left_inj.mp h'
  have h := congrArg (fun f : E →L[ℂ] E => (1/2 : ℂ) • f) he
  change A*B = B*A
  simpa only [← two_smul ℂ,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] using h

include hsq hd in
theorem phaseGraphWeight_commute_differentialKernel : Commute (phaseGraphWeight hT) K := by
  let A := differentialReflection hc
  have h := differentialReflection_dirac hc hsq hd
  have hR := res_commute_of_anticommute hT A h
  have hN := (hR.sub_left (kernelProjection_commute_of_anticommute hT A h (differentialReflection_selfAdjoint hc))).cfc_real
    (fun r : ℝ => (Real.sqrt (1-r))⁻¹)
  have hW : Commute (phaseGraphWeight hT) A :=
    (hR.cfcₙ_nnreal NNReal.sqrt).mul_left hN
  exact commute_kernel_of_reflection hW

include hsq hd in
theorem phase_anticommute_differentialReflection :
    phase hT * differentialReflection hc = -(differentialReflection hc * phase hT) :=
  phase_anticommute hT _ (differentialReflection_dirac hc hsq hd) (differentialReflection_selfAdjoint hc)

include hsq hd in
theorem phase_intertwine_differentialKernel : phase hT*K=(1-K)*phase hT := by
  have h := phase_anticommute_differentialReflection hc hsq hd hT
  unfold differentialReflection at h
  rw [mul_sub,mul_add,sub_mul,add_mul,mul_one,one_mul] at h
  rw [sub_mul,one_mul]
  have he : phase hT*K + phase hT*K = (phase hT-K*phase hT)+(phase hT-K*phase hT) := by
    calc
      _ = (phase hT*K + phase hT*K - phase hT) + phase hT := by abel
      _ = _ := by rw [h]; abel
  have h' := congrArg (fun f : E →L[ℂ] E => (1/2 : ℂ) • f) he
  simpa only [← two_smul ℂ,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] using h'

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.ClosedRange
public import Bost.Lafforgue.Dirac.Transform

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

def kernelProjection : E →L[ℂ] E := by
  letI : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  exact (pker T).starProjection

theorem res_on_kernel {x : E} (hx : x ∈ pker T) : res hT x = x := by
  obtain ⟨hx',he⟩ := mem_pker.mp hx
  have hz : tot T x = 0 := (tot_of_mem hx').trans he
  have ht : tot T x ∈ T.domain := hz.symm ▸ T.domain.zero_mem
  have he' := res_eq hT hx' ht
  simpa only [hz,tot_zero,add_zero] using he'

theorem res_preserves_kernelOrthogonal {x : E} (hx : x ∈ (pker T)ᗮ) :
    res hT x ∈ (pker T)ᗮ := by
  refine ((pker T).mem_orthogonal _).mpr fun y hy => ?_
  rw [← sa_inner' (isSelfAdjoint_res hT),res_on_kernel hT hy]
  exact (pker T).inner_right_of_mem_orthogonal hy hx

theorem res_sub_kernelProjection_apply (x : E) :
    (res hT-kernelProjection hT) x = res hT (x-kernelProjection hT x) := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  have h : kernelProjection hT x ∈ pker T := ((pker T).orthogonalProjectionOnto x).property
  rw [_root_.sub_apply,_root_.map_sub,res_on_kernel hT h]

theorem res_sub_kernelProjection_norm_le {c : ℝ} (hc : 0 < c)
    (h : ∀ x : T.domain, (x : E) ∈ (pker T)ᗮ → ‖(x:E)‖ ≤ c * ‖T x‖) :
    ‖res hT-kernelProjection hT‖ ≤ c^2/(1+c^2) := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  have hc' : 0 ≤ c^2/(1+c^2) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc'
  intro x
  let y := x-kernelProjection hT x
  have hy : y ∈ (pker T)ᗮ := (pker T).sub_starProjection_mem_orthogonal x
  have hxy : ‖y‖ ≤ ‖x‖ := by
    change ‖x - (pker T).starProjection x‖ ≤ ‖x‖
    simpa only [Submodule.starProjection_orthogonal_val] using
      (pker T)ᗮ.norm_starProjection_apply_le x
  let z := res hT y
  have hz : z ∈ (pker T)ᗮ := res_preserves_kernelOrthogonal hT hy
  have hzm : z ∈ T.domain := res_mem hT y
  have h₁ : ‖z‖ ^ 2 ≤ c^2 * ‖tot T z‖ ^ 2 := by
    have hh := h ⟨z,hzm⟩ hz
    rw [tot_of_mem hzm]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg z) hh 2
  have h₂ : ‖z‖ ^ 2 + ‖tot T z‖ ^ 2 ≤ ‖y‖ * ‖z‖ := resFun_norm hT y
  have h₃ : (1+c^2)*‖z‖*‖z‖ ≤ c^2 * ‖y‖ * ‖z‖ := by
    have hm := mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)
    nlinarith
  have hzbound : ‖z‖ ≤ c^2/(1+c^2) * ‖y‖ := by
    by_cases hzero : ‖z‖ = 0
    · rw [hzero]
      positivity
    have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzero)
    have hh := le_of_mul_le_mul_right h₃ hp
    have hpos : 0 < 1+c^2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    simpa only [mul_comm ‖z‖] using hh
  rw [res_sub_kernelProjection_apply hT]
  exact hzbound.trans (mul_le_mul_of_nonneg_left hxy hc')

end Bost.Lafforgue.Dirac

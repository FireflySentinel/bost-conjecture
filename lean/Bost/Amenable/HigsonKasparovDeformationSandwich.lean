module

public import Bost.Amenable.HigsonKasparovDeformationMultiplication
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] (P T : I → H →L[ℂ] H)

theorem sum_partition_norm_sq (hP : ∀ i, IsSelfAdjoint (P i)) (hunit : ∑ i, P i*P i=1) (x : H) :
    ∑ i, ‖P i x‖^2=‖x‖^2 := by
  have h (i : I) : ‖P i x‖^2=RCLike.re ⟪(P i*P i) x,x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    congr 1
    rw [mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left]
    have he : (P i).adjoint=P i := hP i
    rw [he]
  simp only [h]
  change (∑ i, Complex.reCLM ⟪(P i*P i) x,x⟫_ℂ) = ‖x‖^2
  rw [← map_sum Complex.reCLM]
  change Complex.re (∑ i, ⟪(P i*P i) x,x⟫_ℂ) = _
  rw [← sum_inner,← sum_apply,hunit,one_apply_eq_self,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem sandwich_norm_bound (C : ℝ) (hC : 0 ≤ C) (hP : ∀ i, IsSelfAdjoint (P i))
    (hunit : ∑ i, P i*P i=1) (hT : ∀ i, ‖T i‖ ≤ C) :
    ‖∑ i, P i*T i*P i‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro x y hx hy
  have hs (i : I) : ‖⟪(P i*T i*P i) x,y⟫_ℂ‖ ≤ C*(‖P i x‖*‖P i y‖) := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← show (P i).adjoint=P i from hP i,
      ContinuousLinearMap.adjoint_inner_left,show (P i).adjoint=P i from hP i]
    calc
      _ ≤ ‖T i (P i x)‖*‖P i y‖ := norm_inner_le_norm _ _
      _ ≤ (C*‖P i x‖)*‖P i y‖ :=
        mul_le_mul_of_nonneg_right ((T i).le_of_opNorm_le (hT i) _) (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖P i x‖) (fun i => ‖P i y‖)
  rw [sum_partition_norm_sq P hP hunit x,sum_partition_norm_sq P hP hunit y,hx,hy] at hcs
  norm_num at hcs
  rw [sum_apply,sum_inner]
  calc
    _ ≤ ‖∑ i, ⟪(P i*T i*P i) x,y⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖⟪(P i*T i*P i) x,y⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, C*(‖P i x‖*‖P i y‖) := Finset.sum_le_sum fun i _ => hs i
    _ = C*(∑ i, ‖P i x‖*‖P i y‖) := Finset.mul_sum _ _ _ |>.symm
    _ ≤ C := (mul_le_mul_of_nonneg_left hcs hC).trans_eq (mul_one _)

end Bost.Amenable.HigsonKasparov.Deformation

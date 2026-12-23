module

public import Bost.Amenable.HigsonKasparovBottMap

@[expose] public noncomputable section

open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem positiveSpectralPart_apply_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (r slope : ℝ) (T : H →L[ℂ] H) (v : H) (h : T v = slope • v) :
    positiveSpectralPart r T v = ((1/2 : ℝ)*(1+r⁻¹*slope)) • v := by
  change (1/2 : ℝ) • (v+r⁻¹ • T v) = _
  rw [h,smul_smul]
  calc
    _ = (1/2 : ℝ) • ((1:ℝ) • v + (r⁻¹*slope) • v) := by rw [one_smul]
    _ = _ := by rw [← add_smul,smul_smul]

def vacuum (m : ℕ) : Fock m := eK ∅

theorem norm_vacuum (m : ℕ) : ‖vacuum m‖ = 1 := by
  change ‖EuclideanSpace.single (∅ : Finset (Fin m)) (1 : ℂ)‖ = 1
  exact (EuclideanSpace.orthonormal_single (𝕜:=ℂ) (ι:=Finset (Fin m))).norm_eq_one ∅

theorem spinParity_vacuum (m : ℕ) : spinParity m (vacuum m) = vacuum m := by
  rw [spinParity_apply,vacuum,par_eK,Finset.card_empty,pow_zero,one_smul]

theorem complexPosition_zero (m : ℕ) : complexPosition (0 : RealVec m) 0 = 0 := by
  ext i
  rfl

theorem bottOp_axis_vacuum (t : ℝ) : bottOp (m:=m) (t,0,0) (vacuum m) = t • vacuum m := by
  have hzero : clOp (0 : Vec m) = 0 := (clOpRealLinear m).map_zero
  have hr (z : Fock m) : (t:ℂ) • z = t • z := (RCLike.real_smul_eq_coe_smul (K:=ℂ) t z).symm
  change (t:ℂ) • spinParity m (vacuum m) + clOp (complexPosition (0 : RealVec m) 0) (vacuum m) = _
  rw [complexPosition_zero,hzero,spinParity_vacuum,hr,zero_apply,add_zero]

theorem bottRadius_axis (t : ℝ) : bottRadius (m:=m) (t,0,0) = |t| := by
  change Real.sqrt (t^2+‖(0 : RealVec m)‖^2+‖(0 : RealVec m)‖^2) = _
  simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs]

theorem bottFunction_axis_vacuum (f : C₀(ℝ,ℂ)) (t : ℝ) :
    bottFunction (m:=m) f (t,0,0) (vacuum m) = f t • vacuum m := by
  let x : StageSpace m := (t,0,0)
  let Q := positiveSpectralPart (bottRadius x) (bottOp x)
  have hQ := positiveSpectralPart_apply_eigen (bottRadius x) t (bottOp x) (vacuum m)
    (bottOp_axis_vacuum (m:=m) t)
  change Q (vacuum m) = _ at hQ
  rw [bottRadius_axis] at hQ
  change bottFunction f x (vacuum m) = _
  have hR : bottRadius x = |t| := bottRadius_axis t
  have hE := bottSpectralEval_apply x (f (bottRadius x)) (f (-bottRadius x))
  change _ = if bottRadius x = 0 then _ else Q * _ + (1-Q) * _ at hE
  rw [hR] at hE
  rw [bottFunction_apply,hR,hE]
  split_ifs with h
  · have ht : t = 0 := abs_eq_zero.mp h
    subst t
    rw [abs_zero,neg_zero]
    rfl
  · change (Q * (algebraMap ℂ (SpinOps m) (f |t|)) +
      (1-Q) * (algebraMap ℂ (SpinOps m) (f (-|t|)))) (vacuum m) = _
    have hf (s : ℝ) : algebraMap ℂ (SpinOps m) (f s) (vacuum m) = f s • vacuum m := rfl
    rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,hf,hf,map_smul,map_smul,sub_apply,
      one_apply_eq_self,hQ]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht] at h ⊢
      rw [inv_mul_cancel₀ h]
      norm_num
    · have hneg : t < 0 := lt_of_not_ge ht
      rw [abs_of_neg hneg,neg_neg]
      have hInv : (-t)⁻¹*t = -1 := by rw [inv_neg,neg_mul,inv_mul_cancel₀ (ne_of_lt hneg)]
      rw [hInv]
      norm_num

theorem isometry_finiteBottMap (m : ℕ) : Isometry (finiteBottMap m) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (finiteBottMap m) f)
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  let x : StageSpace m := (t,0,0)
  calc
    ‖f t‖ = ‖f t • vacuum m‖ := by rw [norm_smul,norm_vacuum,mul_one]
    _ = ‖bottFunction (m:=m) f x (vacuum m)‖ := congrArg norm (bottFunction_axis_vacuum f t).symm
    _ ≤ ‖bottFunction (m:=m) f x‖ := by
      simpa only [norm_vacuum,mul_one] using (bottFunction (m:=m) f x).le_opNorm (vacuum m)
    _ ≤ ‖finiteBottMap m f‖ := (bottFunction (m:=m) f).toBCF.norm_coe_le_norm x

end Bost.Amenable.HigsonKasparov

module

public import Bost.Amenable.HigsonKasparovBottNorm
public import Bost.Amenable.HigsonKasparovTripleTransition

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem bottBoundedScalar_neg (x : ℝ) : bottBoundedScalar (-x) = -bottBoundedScalar x := by
  simp only [bottBoundedScalar,neg_sq,neg_div]

theorem bottCutoff_neg (n : ℕ) (x : ℝ) : bottCutoff n (-x) = bottCutoff n x := by rw [bottCutoff,bottCutoff,abs_neg]

theorem bottApproximant_neg (n : ℕ) (x : ℝ) : bottApproximant n (-x) = -(bottApproximant n x) := by
  change ((bottBoundedScalar (-x)*bottCutoff n (-x):ℝ):ℂ) = -((bottBoundedScalar x*bottCutoff n x:ℝ):ℂ)
  rw [bottBoundedScalar_neg,bottCutoff_neg,neg_mul,Complex.ofReal_neg]

theorem bottFunction_approximant (n : ℕ) (x : StageSpace m) :
    bottFunction (bottApproximant n) x = bottCutoff n (bottRadius x) • normalizedBott x := by
  rw [bottFunction_apply,bottSpectralEval_apply]
  split_ifs with h
  · rw [h,neg_zero]
    have he : bottApproximant n 0 = 0 := by
      change (((0:ℝ)/Real.sqrt (1+0^2)*bottCutoff n 0 : ℝ):ℂ) = _
      rw [zero_div,zero_mul,Complex.ofReal_zero]
    rw [he,map_zero,normalizedBott,bottOp_zero_of_radius_zero x h]
    apply ContinuousLinearMap.ext
    intro v
    change (0:Fock m) = bottCutoff n 0 • (bottWeight x)⁻¹ • (0:Fock m)
    rw [smul_zero,smul_zero]
  · rw [bottApproximant_neg,map_neg]
    let r := bottRadius x
    let c := bottCutoff n r
    let s := (bottWeight x)⁻¹
    let Q := positiveSpectralPart r (bottOp x)
    have hs : bottApproximant n r = (r*c*s:ℝ) := by
      change (((r/Real.sqrt (1+r^2))*c:ℝ):ℂ) = _
      congr 1
      change r/Real.sqrt (1+r^2)*c = r*c*(Real.sqrt (1+r^2))⁻¹
      ring
    have hc : algebraMap ℂ (SpinOps m) (bottApproximant n r) = (r*c*s:ℝ) • (1:SpinOps m) := by
      rw [hs]
      exact (Algebra.algebraMap_eq_smul_one _).trans
        (RCLike.real_smul_eq_coe_smul (K:=ℂ) (r*c*s) (1:SpinOps m)).symm
    change Q*algebraMap ℂ (SpinOps m) (bottApproximant n r)+
      (1-Q)*(-algebraMap ℂ (SpinOps m) (bottApproximant n r)) =
        c • normalizedBott x
    rw [hc]
    have hQ : r • (Q+Q-1) = bottOp x := positiveSpectralPart_scaled r h (bottOp x)
    calc
      _ = (r*c*s:ℝ) • (Q+Q-1) := by
        apply ContinuousLinearMap.ext
        intro v
        change Q ((r*c*s) • v)+(1-Q) (-((r*c*s) • v)) = (r*c*s) • ((Q+Q-1) v)
        rw [map_neg,Q.map_smul_of_tower,(1-Q).map_smul_of_tower,← sub_eq_add_neg,← smul_sub]
        congr 1
        change Q v-(v-Q v) = Q v+Q v-v
        abel
      _ = c • normalizedBott x := by
        have he : r*c*s = (c*s)*r := by ring
        rw [he]
        calc
          _ = (c*s) • (r • (Q+Q-1)) := (smul_smul _ _ _).symm
          _ = c • normalizedBott x := by
            rw [hQ]
            exact (smul_smul c s (bottOp x)).symm

theorem bottFunction_approximant_error (n : ℕ) (x : StageSpace m) :
    ‖bottFunction (bottApproximant n) x-normalizedBott x‖ ≤ bottRadius x/(n+1:ℝ) := by
  rw [bottFunction_approximant]
  have he : bottCutoff n (bottRadius x) • normalizedBott x-normalizedBott x =
    (bottCutoff n (bottRadius x)-1) • normalizedBott x := by
    apply ContinuousLinearMap.ext
    intro v
    change bottCutoff n (bottRadius x) • normalizedBott x v-normalizedBott x v =
      (bottCutoff n (bottRadius x)-1) • normalizedBott x v
    rw [sub_smul,one_smul]
  rw [he,norm_smul,Real.norm_eq_abs]
  have h := bottCutoff_error n (bottRadius x)
  rw [abs_of_nonneg (bottRadius_nonneg x)] at h
  exact (mul_le_mul h (norm_normalizedBott_le x) (norm_nonneg _) (div_nonneg (bottRadius_nonneg x) (by positivity))).trans_eq (mul_one _)

theorem normalizedBott_linear_covariance (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (x : StageSpace m) :
    stageFiberAction u (normalizedBott x) = normalizedBott (x.1,u x.2.1,u x.2.2) := by
  have hr : bottWeight (x.1,u x.2.1,u x.2.2) = bottWeight x := by
    simp only [bottWeight,bottRadius_sq,u.norm_map]
  rw [normalizedBott,normalizedBott,hr]
  let a : ℝ := (bottWeight x)⁻¹
  have he (T : SpinOps m) : a • T = (a:ℂ) • T :=
    RCLike.real_smul_eq_coe_smul (K:=ℂ) a T
  change stageFiberAction u (a • bottOp x) = a • bottOp (x.1,u x.2.1,u x.2.2)
  rw [he (bottOp x),he (bottOp (x.1,u x.2.1,u x.2.2))]
  exact ((stageFiberAction u).toAlgEquiv.toLinearEquiv.map_smul (a:ℂ) (bottOp x)).trans
    (congrArg (fun T : SpinOps m => (a:ℂ) • T) (bottOp_coordinates_covariance u x))

theorem bottOp_translation_difference (x : StageSpace m) (b : RealVec m) :
    bottOp (x.1,x.2.1,x.2.2+b)-bottOp x = clOp (complexPosition 0 b) := by
  have h : complexPosition x.2.1 (x.2.2+b) = complexPosition x.2.1 x.2.2+complexPosition 0 b := by
    ext i
    change Complex.mk (x.2.2 i+b i) (x.2.1 i) = Complex.mk (x.2.2 i) (x.2.1 i)+Complex.mk (b i) 0
    apply Complex.ext <;> simp
  rw [bottOp,bottOp,h]
  have he : clOp (complexPosition x.2.1 x.2.2+complexPosition 0 b) =
    clOp (complexPosition x.2.1 x.2.2)+clOp (complexPosition 0 b) :=
    (clOpRealLinear m).map_add _ _
  rw [he]
  abel

theorem norm_bottOp_translation_difference (x : StageSpace m) (b : RealVec m) :
    ‖bottOp (x.1,x.2.1,x.2.2+b)-bottOp x‖ = ‖b‖ := by
  rw [bottOp_translation_difference,norm_clOp]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_complexPosition,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]

def bottTranslationDifference (b : RealVec m) : Stage m where
  toFun x := normalizedBott (x.1,x.2.1,x.2.2+b)-normalizedBott x
  continuous_toFun := ((continuous_normalizedBott m).comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const)))).sub
    (continuous_normalizedBott m)
  zero_at_infty' := by
    apply squeeze_zero_norm (a:=fun x => 2*‖b‖/bottWeight x)
    · intro x
      rw [norm_sub_rev]
      exact (normalizedBott_difference_bound x (x.1,x.2.1,x.2.2+b)).trans_eq (by rw [norm_sub_rev,norm_bottOp_translation_difference])
    · have h := tendsto_inv_atTop_zero.comp
        (tendsto_atTop_mono (fun x => bottRadius_le_weight x) (tendsto_bottRadius m))
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using h.const_mul (2*‖b‖)

theorem norm_bottTranslationDifference_le (b : RealVec m) :
    ‖bottTranslationDifference b‖ ≤ 2*‖b‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖normalizedBott (x.1,x.2.1,x.2.2+b)-normalizedBott x‖ ≤ _
  rw [norm_sub_rev]
  refine (normalizedBott_difference_bound x _).trans ?_
  rw [norm_sub_rev,norm_bottOp_translation_difference]
  exact div_le_self (by positivity) (one_le_bottWeight x)

end Bost.Amenable.HigsonKasparov

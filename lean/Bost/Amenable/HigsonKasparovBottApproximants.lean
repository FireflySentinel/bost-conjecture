module

public import Bost.Amenable.HigsonKasparovLocalStageLimit
public import Bost.Amenable.HigsonKasparovAffineCenterDensity
public import Bost.Amenable.HigsonKasparovStrictLimit
public import Bost.Amenable.HigsonKasparovAffineStrongContinuity

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

def bottBoundedScalar (x : ℝ) : ℝ := x/Real.sqrt (1+x^2)

theorem continuous_bottBoundedScalar : Continuous bottBoundedScalar :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt (fun x => Real.sqrt_ne_zero'.mpr (by positivity))

theorem abs_bottBoundedScalar_le (x : ℝ) : |bottBoundedScalar x| ≤ 1 := by
  rw [bottBoundedScalar,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)),one_mul]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  linarith

def bottCutoff (n : ℕ) (x : ℝ) : ℝ := max 0 (1-|x|/(n+1:ℝ))

theorem continuous_bottCutoff (n : ℕ) : Continuous (bottCutoff n) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const _))

theorem bottCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bottCutoff n x := le_max_left _ _

theorem bottCutoff_le_one (n : ℕ) (x : ℝ) : bottCutoff n x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem bottCutoff_eq_zero (n : ℕ) (x : ℝ) (hx : (n+1:ℝ) ≤ |x|) : bottCutoff n x = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hx)

theorem bottCutoff_error (n : ℕ) (x : ℝ) : |bottCutoff n x-1| ≤ |x|/(n+1:ℝ) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (bottCutoff_le_one n x)),neg_sub]
  unfold bottCutoff
  linarith [le_max_right 0 (1-|x|/(n+1:ℝ))]

def bottApproximant (n : ℕ) : C₀(ℝ,ℂ) where
  toFun x := (bottBoundedScalar x*bottCutoff n x : ℝ)
  continuous_toFun := Complex.continuous_ofReal.comp (continuous_bottBoundedScalar.mul (continuous_bottCutoff n))
  zero_at_infty' := by
    apply tendsto_const_nhds.congr'
    apply (hasBasis_cocompact.eventually_iff.mpr _)
    refine ⟨closedBall 0 (n+1:ℝ),isCompact_closedBall _ _,?_⟩
    intro x hx
    change x ∉ closedBall (0:ℝ) (n+1:ℝ) at hx
    have h : (n+1:ℝ) ≤ |x| := le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using hx))
    change (0:ℂ) = ((bottBoundedScalar x*bottCutoff n x:ℝ):ℂ)
    rw [bottCutoff_eq_zero n x h,mul_zero,Complex.ofReal_zero]

theorem norm_bottApproximant_le (n : ℕ) : ‖bottApproximant n‖ ≤ 1 := by
  change ‖(bottApproximant n).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro x
  change ‖((bottBoundedScalar x*bottCutoff n x:ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (bottCutoff_nonneg n x)]
  exact (mul_le_mul (abs_bottBoundedScalar_le x) (bottCutoff_le_one n x) (bottCutoff_nonneg n x) zero_le_one).trans_eq (mul_one _)

theorem bottApproximant_error (n : ℕ) (x : ℝ) :
    ‖bottApproximant n x-(bottBoundedScalar x:ℂ)‖ ≤ |x|/(n+1:ℝ) := by
  change ‖((bottBoundedScalar x*bottCutoff n x:ℝ):ℂ)-(bottBoundedScalar x:ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,← mul_sub_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (abs_bottBoundedScalar_le x) (bottCutoff_error n x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem locallyUniformCauchy_bottApproximant : LocallyUniformCauchy (fun n x => bottApproximant n x) := by
  intro K hK ε hε
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
  have h : Tendsto (fun n : ℕ => max 0 R/(n+1:ℝ)) atTop (𝓝 0) := by
    have he := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max 0 R)
    simpa only [mul_one_div,mul_zero] using he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun i hi j hj x hx => ?_⟩
  have hxR : |x| ≤ max 0 R := (hR (mem_image_of_mem abs hx)).trans (le_max_right _ _)
  have h₁ (k : ℕ) (hk : N ≤ k) : ‖bottApproximant k x-(bottBoundedScalar x:ℂ)‖ < ε/2 :=
    (bottApproximant_error k x).trans_lt ((div_le_div_of_nonneg_right hxR (by positivity)).trans_lt (hN k hk))
  calc
    _ ≤ ‖bottApproximant i x-(bottBoundedScalar x:ℂ)‖+‖bottApproximant j x-(bottBoundedScalar x:ℂ)‖ := by
      rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (bottApproximant j x)]
      exact dist_triangle _ _ _
    _ < ε := by linarith [h₁ i hi,h₁ j hj]

theorem norm_bottFunction_le {m : ℕ} (f : C₀(ℝ,ℂ)) : ‖bottFunction (m:=m) f‖ ≤ ‖f‖ := by
  change ‖(bottFunction (m:=m) f).toBCF‖ ≤ ‖f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  exact (spectralPair_norm_le (StarAlgHom.ofId ℂ (SpinOps m)) (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x)
    (bottOp_sq x) (bottScalarCommute x) (f (bottRadius x)) (f (-bottRadius x))).trans
      (max_le (f.toBCF.norm_coe_le_norm _) (f.toBCF.norm_coe_le_norm _))

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def globalBottApproximant (n : ℕ) : HilbertAlgebra H :=
  hilbertStageInclude H (affineOriginStage H) (bottFunction (bottApproximant n))

theorem norm_globalBottApproximant (n : ℕ) : ‖globalBottApproximant H n‖ ≤ 1 := by
  rw [globalBottApproximant,norm_hilbertStageInclude]
  exact (norm_bottFunction_le (m:=finiteAffineDim H (affineOriginStage H)) (bottApproximant n)).trans
    (norm_bottApproximant_le n)

theorem globalBottApproximant_cauchy_stage_left (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    CauchySeq (fun n => globalBottApproximant H n * hilbertStageInclude H P f) := by
  obtain ⟨Q,h₁,h₂⟩ := exists_ge_ge (affineOriginStage H) P
  let b (n : ℕ) : finiteAffineAlg Q := finiteAffineTransition h₁ (bottFunction (bottApproximant n))
  let a := finiteAffineTransition h₂ f
  have hb : ∀ n, ‖b n‖ ≤ 1 := fun n =>
    (norm_finiteAffineTransition h₁ _).trans_le
      ((norm_bottFunction_le (bottApproximant n)).trans (norm_bottApproximant_le n))
  have hloc : LocallyUniformCauchy (fun n x => b n x) :=
    locallyUniformCauchy_affineTransition h₁ (locallyUniformCauchy_bottFunction locallyUniformCauchy_bottApproximant _)
  have hc := cauchySeq_mul_stage_of_locallyUniform hloc 1 zero_le_one hb a
  have he (n : ℕ) : globalBottApproximant H n * hilbertStageInclude H P f = hilbertStageInclude H Q (b n*a) := by
    rw [globalBottApproximant,← hilbertStageInclude_map H _ Q h₁,← hilbertStageInclude_map H P Q h₂,map_mul]
  simp_rw [he]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  simp_rw [hilbertStageInclude_dist]
  exact Metric.cauchySeq_iff.mp hc ε hε

theorem globalBottApproximant_cauchy_stage_right (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    CauchySeq (fun n => hilbertStageInclude H P f*globalBottApproximant H n) := by
  obtain ⟨Q,h₁,h₂⟩ := exists_ge_ge (affineOriginStage H) P
  let b (n : ℕ) : finiteAffineAlg Q := finiteAffineTransition h₁ (bottFunction (bottApproximant n))
  let a := finiteAffineTransition h₂ f
  have hb : ∀ n, ‖b n‖ ≤ 1 := fun n =>
    (norm_finiteAffineTransition h₁ _).trans_le
      ((norm_bottFunction_le (bottApproximant n)).trans (norm_bottApproximant_le n))
  have hloc : LocallyUniformCauchy (fun n x => b n x) :=
    locallyUniformCauchy_affineTransition h₁ (locallyUniformCauchy_bottFunction locallyUniformCauchy_bottApproximant _)
  have hc := cauchySeq_stage_mul_of_locallyUniform hloc 1 zero_le_one hb a
  have he (n : ℕ) : hilbertStageInclude H P f*globalBottApproximant H n = hilbertStageInclude H Q (a*b n) := by
    rw [globalBottApproximant,← hilbertStageInclude_map H _ Q h₁,← hilbertStageInclude_map H P Q h₂,map_mul]
  simp_rw [he]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  simp_rw [hilbertStageInclude_dist]
  exact Metric.cauchySeq_iff.mp hc ε hε

theorem globalBottApproximant_cauchy_left (x : HilbertAlgebra H) :
    CauchySeq (fun n => globalBottApproximant H n*x) := by
  apply StrongLimit.cauchy_all_of_dense (StrictLimit.left (globalBottApproximant H)) 1 zero_le_one
    (StrictLimit.norm_left _ _ zero_le_one (norm_globalBottApproximant H)) (dense_hilbertStageIncludes H) _ x
  intro a ha
  obtain ⟨P,f,rfl⟩ := mem_iUnion.mp ha
  exact globalBottApproximant_cauchy_stage_left H P f

theorem globalBottApproximant_cauchy_right (x : HilbertAlgebra H) :
    CauchySeq (fun n => x*globalBottApproximant H n) := by
  apply StrongLimit.cauchy_all_of_dense (StrictLimit.right (globalBottApproximant H)) 1 zero_le_one
    (StrictLimit.norm_right _ _ zero_le_one (norm_globalBottApproximant H)) (dense_hilbertStageIncludes H) _ x
  intro a ha
  obtain ⟨P,f,rfl⟩ := mem_iUnion.mp ha
  exact globalBottApproximant_cauchy_stage_right H P f

def globalBottTransform : 𝓜(ℂ,HilbertAlgebra H) :=
  StrictLimit.multiplier (globalBottApproximant H) 1 zero_le_one (norm_globalBottApproximant H)
    (globalBottApproximant_cauchy_left H) (globalBottApproximant_cauchy_right H)

end Bost.Amenable.HigsonKasparov

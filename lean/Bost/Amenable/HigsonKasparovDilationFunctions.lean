module

public import Bost.Amenable.HigsonKasparovDualDiracMorphism

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Polynomial
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

def unitTime : Ici (1:ℝ) := ⟨1,self_mem_Ici⟩

theorem dilation_unitTime (f : C₀(ℝ,ℂ)) : dilation unitTime f = f := by
  ext x
  change f ((1:ℝ)⁻¹*x) = f x
  rw [inv_one,one_mul]

def bottTimes (g : ℂ → ℂ) (hg : Continuous g) (c : ℝ) (k : C₀(ℝ,ℂ)) : C₀(ℝ,ℂ) where
  toFun x := g (bottBoundedScalar (c*x))*k x
  continuous_toFun := (hg.comp (Complex.continuous_ofReal.comp
    (continuous_bottBoundedScalar.comp (continuous_const.mul continuous_id)))).mul (map_continuous k)
  zero_at_infty' := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
      (hg.comp Complex.continuous_ofReal).continuousOn
    refine squeeze_zero_norm (a:=fun x => M*‖k x‖) (fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ (abs_le.mp (abs_bottBoundedScalar_le _))) (norm_nonneg _)
    · have h := (ZeroAtInftyContinuousMapClass.zero_at_infty k).norm.const_mul M
      rwa [norm_zero,mul_zero] at h

theorem bottTimes_apply (g : ℂ → ℂ) (hg : Continuous g) (c : ℝ) (k : C₀(ℝ,ℂ)) (x : ℝ) :
    bottTimes g hg c k x = g (bottBoundedScalar (c*x))*k x := rfl

theorem norm_bottTimes_sub_le {g h : ℂ → ℂ} (hg : Continuous g) (hh : Continuous h) (c : ℝ)
    (k : C₀(ℝ,ℂ)) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ s ∈ Icc (-1:ℝ) 1, ‖g s-h s‖ ≤ ε) :
    ‖bottTimes g hg c k-bottTimes h hh c k‖ ≤ ε*‖k‖ := by
  change ‖(bottTimes g hg c k-bottTimes h hh c k).toBCF‖ ≤ ε*‖k‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖g (bottBoundedScalar (c*x))*k x-h (bottBoundedScalar (c*x))*k x‖ ≤ ε*‖k‖
  rw [← sub_mul,norm_mul]
  exact mul_le_mul (he _ (abs_le.mp (abs_bottBoundedScalar_le _)))
    (k.toBCF.norm_coe_le_norm x) (norm_nonneg _) hε

theorem one_sub_abs_bottBoundedScalar_le (y : ℝ) : 1-|bottBoundedScalar y| ≤ (1+y^2)⁻¹ := by
  have h := bottScalar_square_defect y
  have h₁ := abs_bottBoundedScalar_le y
  have h₂ : |bottBoundedScalar y|^2 = bottBoundedScalar y^2 := sq_abs _
  nlinarith [abs_nonneg (bottBoundedScalar y)]

theorem bottBoundedScalar_nonneg_iff (y : ℝ) : 0 ≤ bottBoundedScalar y ↔ 0 ≤ y := by
  rw [bottBoundedScalar,le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)),zero_mul]

theorem abs_bottBoundedScalar_sub_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |bottBoundedScalar (c*x)-bottBoundedScalar x| ≤ (1+(c*x)^2)⁻¹+(1+x^2)⁻¹ := by
  have h₁ := one_sub_abs_bottBoundedScalar_le (c*x)
  have h₂ := one_sub_abs_bottBoundedScalar_le x
  have h₃ := abs_bottBoundedScalar_le (c*x)
  have h₄ := abs_bottBoundedScalar_le x
  have h₅ : (0:ℝ) ≤ (1+(c*x)^2)⁻¹ := by positivity
  have h₆ : (0:ℝ) ≤ (1+x^2)⁻¹ := by positivity
  have he : |bottBoundedScalar (c*x)-bottBoundedScalar x| =
      |(|bottBoundedScalar (c*x)|)-(|bottBoundedScalar x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg ((bottBoundedScalar_nonneg_iff _).mpr (mul_nonneg hc.le h)),
        abs_of_nonneg ((bottBoundedScalar_nonneg_iff _).mpr h)]
    · have hn (y : ℝ) (hy : y ≤ 0) : bottBoundedScalar y ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hy (Real.sqrt_nonneg _)
      rw [abs_of_nonpos (hn _ (mul_nonpos_of_nonneg_of_nonpos hc.le h)),abs_of_nonpos (hn _ h),
        neg_sub_neg,abs_sub_comm]
  rw [he,abs_le]
  constructor <;> linarith

def bottDilationDefect (s : Ici (1:ℝ)) : C₀(ℝ,ℂ) where
  toFun x := ((bottBoundedScalar ((s:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((continuous_bottBoundedScalar.comp (continuous_const.mul continuous_id)).sub
      continuous_bottBoundedScalar)
  zero_at_infty' := by
    have hc : (0:ℝ) < (s:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le s.property)
    have h (a : ℝ) (ha : 0 < a) :
        Tendsto (fun x : ℝ => (1+(a*x)^2)⁻¹) (cocompact ℝ) (𝓝 0) := by
      have h₁ : Tendsto (fun x : ℝ => (a*‖x‖)^2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_norm_cocompact_atTop.const_mul_atTop ha)
      have h₂ : Tendsto (fun x : ℝ => 1+(a*x)^2) (cocompact ℝ) atTop := by
        refine (tendsto_atTop_add_const_left _ 1 h₁).congr fun x => ?_
        rw [mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
      exact tendsto_inv_atTop_zero.comp h₂
    refine squeeze_zero_norm (a:=fun x => (1+((s:ℝ)⁻¹*x)^2)⁻¹+(1+x^2)⁻¹) (fun x => ?_) ?_
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_bottBoundedScalar_sub_le hc x
    · have h' := (h _ hc).add (h 1 one_pos)
      simpa only [one_mul,add_zero] using h'

theorem star_bottDilationDefect (s : Ici (1:ℝ)) :
    star (bottDilationDefect s) = bottDilationDefect s := by
  ext x
  exact Complex.conj_ofReal _

theorem norm_bottDilationDefect_le (s : Ici (1:ℝ)) : ‖bottDilationDefect s‖ ≤ 2 := by
  change ‖(bottDilationDefect s).toBCF‖ ≤ 2
  refine (BoundedContinuousFunction.norm_le zero_le_two).mpr fun x => ?_
  change ‖((bottBoundedScalar ((s:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ)‖ ≤ 2
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (abs_bottBoundedScalar_le _)
    (abs_bottBoundedScalar_le _)).trans_eq one_add_one_eq_two)

theorem tendsto_bottApproximant_mul (k : C₀(ℝ,ℂ)) :
    Tendsto (fun n => bottApproximant n*k) atTop (𝓝 (bottTimes id continuous_id 1 k)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hz := (ZeroAtInftyContinuousMapClass.zero_at_infty k).eventually
    (Metric.ball_mem_nhds 0 (half_pos hε))
  obtain ⟨K,hK,hKk⟩ := hasBasis_cocompact.eventually_iff.mp hz
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have h : Tendsto (fun n : ℕ => max R 0*‖k‖/(n+1:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max R 0*‖k‖)
    simpa only [mul_one_div,mul_zero] using h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change dist (bottApproximant n*k).toBCF (bottTimes id continuous_id 1 k).toBCF ≤ ε/2
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x => ?_
  have he : dist ((bottApproximant n*k).toBCF x) ((bottTimes id continuous_id 1 k).toBCF x) =
      |bottCutoff n x-1| *(|bottBoundedScalar x| *‖k x‖) := by
    change dist (((bottBoundedScalar x*bottCutoff n x : ℝ) : ℂ)*k x)
      (((bottBoundedScalar (1*x) : ℝ) : ℂ)*k x) = _
    rw [one_mul,dist_eq_norm,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← mul_sub_one,abs_mul]
    ring
  rw [he]
  have h₁ := abs_bottBoundedScalar_le x
  by_cases hx : x ∈ K
  · have h₂ : |bottCutoff n x-1| ≤ max R 0/(n+1:ℝ) := by
      refine (bottCutoff_error n x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact (hR x hx).trans (le_max_left _ _)
    refine (mul_le_mul h₂ ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      (k.toBCF.norm_coe_le_norm x)) (by positivity) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact (hN n hn).le
  · have h₂ : |bottCutoff n x-1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (bottCutoff_le_one n x)),neg_sub]
      have : 0 ≤ bottCutoff n x := le_max_left _ _
      linarith
    have h₃ := hKk hx
    rw [dist_zero_right] at h₃
    exact ((mul_le_of_le_one_left (by positivity) h₂).trans
      (mul_le_of_le_one_left (norm_nonneg _) h₁)).trans h₃.le

theorem bottSpectralEval_smul {m : ℕ} {c : ℝ} (hc : 0 < c) (x : StageSpace m) (a : ℂ × ℂ) :
    bottSpectralEval (c • x) a = bottSpectralEval x a := by
  obtain ⟨a,b⟩ := a
  have hr : bottRadius (c • x) = c*bottRadius x := by
    apply (sq_eq_sq₀ (bottRadius_nonneg _) (mul_nonneg hc.le (bottRadius_nonneg _))).mp
    rw [mul_pow,bottRadius_sq,bottRadius_sq]
    change (c*x.1)^2+‖c • x.2.1‖^2+‖c • x.2.2‖^2 = _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hc.le]
    ring
  have hT : bottOp (c • x) = c • bottOp x := by
    have hz : complexPosition (c • x.2.1) (c • x.2.2) = c • complexPosition x.2.1 x.2.2 := by
      ext i
      change Complex.mk (c*x.2.2 i) (c*x.2.1 i) = (c:ℂ)*Complex.mk (x.2.2 i) (x.2.1 i)
      apply Complex.ext <;> simp
    have hcl : clOp (c • complexPosition x.2.1 x.2.2) = c • clOp (complexPosition x.2.1 x.2.2) :=
      (clOpRealLinear m).map_smul c _
    have hpar : ((c*x.1 : ℝ):ℂ) • spinParity m = c • ((x.1:ℂ) • spinParity m) := by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) c ((x.1:ℂ) • spinParity m),smul_smul,
        Complex.ofReal_mul]
      rfl
    change ((c*x.1 : ℝ):ℂ) • spinParity m+clOp (complexPosition (c • x.2.1) (c • x.2.2)) =
      c • ((x.1:ℂ) • spinParity m+clOp (complexPosition x.2.1 x.2.2))
    rw [hz,hcl,hpar]
    exact (smul_add c _ _).symm
  have hP : positiveSpectralPart (bottRadius (c • x)) (bottOp (c • x)) =
      positiveSpectralPart (bottRadius x) (bottOp x) := by
    rw [positiveSpectralPart,positiveSpectralPart,hr,hT,smul_smul,mul_inv,mul_right_comm,
      inv_mul_cancel₀ hc.ne',one_mul]
  have hz : bottRadius (c • x) = 0 ↔ bottRadius x = 0 := by
    rw [hr,mul_eq_zero,or_iff_right hc.ne']
  rw [bottSpectralEval_apply,bottSpectralEval_apply,hP]
  simp only [hz]

theorem bottFunction_bottDilationDefect {m : ℕ} (s : Ici (1:ℝ)) (x : StageSpace m) :
    bottFunction (bottDilationDefect s) x = normalizedBott ((s:ℝ)⁻¹ • x)-normalizedBott x := by
  have hc : (0:ℝ) < (s:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le s.property)
  have hv (y : StageSpace m) : bottSpectralEval y
      (((bottBoundedScalar (bottRadius y) : ℝ) : ℂ),
        ((bottBoundedScalar (-bottRadius y) : ℝ) : ℂ)) = normalizedBott y := by
    have h₁ : bottBoundedScalar (bottRadius y) = (bottWeight y)⁻¹*bottRadius y := by
      rw [inv_mul_eq_div]
      rfl
    have h₂ : bottBoundedScalar (-bottRadius y) = -((bottWeight y)⁻¹*bottRadius y) := by
      rw [← h₁,bottBoundedScalar,bottBoundedScalar,neg_sq,neg_div]
    rw [h₁,h₂]
    exact bottSpectralEval_normalized y
  have hr : bottRadius ((s:ℝ)⁻¹ • x) = (s:ℝ)⁻¹*bottRadius x := by
    apply (sq_eq_sq₀ (bottRadius_nonneg _) (mul_nonneg hc.le (bottRadius_nonneg _))).mp
    rw [mul_pow,bottRadius_sq,bottRadius_sq]
    change ((s:ℝ)⁻¹*x.1)^2+‖(s:ℝ)⁻¹ • x.2.1‖^2+‖(s:ℝ)⁻¹ • x.2.2‖^2 = _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hc.le]
    ring
  have h₁ := hv ((s:ℝ)⁻¹ • x)
  rw [hr,bottSpectralEval_smul hc,← mul_neg] at h₁
  rw [bottFunction_apply,← h₁,← hv x,← map_sub,Prod.mk_sub_mk]
  change _ = bottSpectralEval x (((bottBoundedScalar ((s:ℝ)⁻¹*bottRadius x) : ℝ) : ℂ)-
      ((bottBoundedScalar (bottRadius x) : ℝ) : ℂ),
    ((bottBoundedScalar ((s:ℝ)⁻¹*-bottRadius x) : ℝ) : ℂ)-
      ((bottBoundedScalar (-bottRadius x) : ℝ) : ℂ))
  rw [← Complex.ofReal_sub,← Complex.ofReal_sub]
  rfl

theorem norm_stage_defect_le {m : ℕ} (s : Ici (1:ℝ)) (b c : RealVec m) (D : Stage m)
    (hD : ∀ x, D x = normalizedBott ((s:ℝ)⁻¹ • shiftBottStage b x)-
      normalizedBott ((s:ℝ)⁻¹ • shiftBottStage c x)) : ‖D‖ ≤ 2*‖c-b‖/(s:ℝ) := by
  have hs : (0:ℝ) < s := zero_lt_one.trans_le s.property
  change ‖D.toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖D x‖ ≤ _
  rw [hD]
  let y := (s:ℝ)⁻¹ • shiftBottStage c x
  let d := (s:ℝ)⁻¹ • (c-b)
  have hy : (s:ℝ)⁻¹ • shiftBottStage b x = (y.1,y.2.1,y.2.2+d) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (s:ℝ)⁻¹ • (x.2.2-b) = (s:ℝ)⁻¹ • (x.2.2-c)+(s:ℝ)⁻¹ • (c-b)
    rw [← smul_add,sub_add_sub_cancel]
  rw [hy]
  have h := ((bottTranslationDifference d).toBCF.norm_coe_le_norm y).trans
    (norm_bottTranslationDifference_le d)
  refine h.trans_eq ?_
  rw [show ‖d‖ = (s:ℝ)⁻¹*‖c-b‖ by rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le]]
  ring

theorem norm_finiteAffineTransition_defect_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P P' Q : FiniteAffineStage H} (h : P ≤ Q) (h' : P' ≤ Q)
    (hP : finiteAffineDim H P = 0) (hP' : finiteAffineDim H P' = 0) (s : Ici (1:ℝ)) :
    ‖bottShiftDifference (finiteStageOffset h') (finiteStageOffset h)+
      (finiteAffineTransition h' (bottFunction (bottDilationDefect s))-
        finiteAffineTransition h (bottFunction (bottDilationDefect s)))‖ ≤
      2*‖finiteStageOffset h-finiteStageOffset h'‖/(s:ℝ) := by
  refine norm_stage_defect_le s (finiteStageOffset h') (finiteStageOffset h) _ fun x => ?_
  change bottShiftDifference (finiteStageOffset h') (finiteStageOffset h) x+
    (finiteAffineTransition h' (bottFunction (bottDilationDefect s)) x-
      finiteAffineTransition h (bottFunction (bottDilationDefect s)) x) = _
  rw [finiteAffineTransition_bottFunction_zeroDim h' hP',
    finiteAffineTransition_bottFunction_zeroDim h hP,bottFunction_bottDilationDefect,
    bottFunction_bottDilationDefect,bottShiftDifference_apply]
  abel

theorem bottBoundedScalar_inv_mul {s : ℝ} (hs : 0 < s) (x : ℝ) :
    bottBoundedScalar (s⁻¹*x) = x/Real.sqrt (s^2+x^2) := by
  have h : Real.sqrt (s^2+x^2) = s*Real.sqrt (1+(s⁻¹*x)^2) := by
    rw [show s^2+x^2 = s^2*(1+(s⁻¹*x)^2) by field_simp,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hs.le]
  rw [bottBoundedScalar,h]
  field_simp

theorem abs_bottBoundedScalar_dilation_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (x : ℝ) :
    |bottBoundedScalar (s⁻¹*x)-bottBoundedScalar (t⁻¹*x)| ≤ |s-t| := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have ht' : 0 < t := zero_lt_one.trans_le ht
  rw [bottBoundedScalar_inv_mul hs',bottBoundedScalar_inv_mul ht']
  let a := Real.sqrt (s^2+x^2)
  let b := Real.sqrt (t^2+x^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 1 ≤ b := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow]
    nlinarith [sq_nonneg x]
  have hx : |x| ≤ a := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h : |b-a| ≤ |s-t| := by
    have h := abs_norm_sub_norm_le (Complex.mk t x) (Complex.mk s x)
    have hn (r : ℝ) : ‖Complex.mk r x‖ = Real.sqrt (r^2+x^2) := by
      rw [Complex.norm_def,Complex.normSq_mk,pow_two,pow_two]
    have hd : Complex.mk t x-Complex.mk s x = ((t-s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hn,hn,hd,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm t s] at h
    exact h
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  change |x/a-x/b| ≤ |s-t|
  rw [div_sub_div _ _ ha.ne' hb₀.ne',abs_div,abs_of_pos (mul_pos ha hb₀),
    div_le_iff₀ (mul_pos ha hb₀),mul_comm x,← sub_mul,abs_mul]
  refine mul_le_mul h (hx.trans (le_mul_of_one_le_right ha.le hb)) (abs_nonneg _) (abs_nonneg _)

theorem continuous_bottDilationDefect : Continuous bottDilationDefect := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) fun s t => ?_).continuous
  rw [NNReal.coe_one,one_mul]
  change dist (bottDilationDefect s).toBCF (bottDilationDefect t).toBCF ≤ dist s t
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
  change dist (((bottBoundedScalar ((s:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ))
    (((bottBoundedScalar ((t:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ)) ≤ dist (s:ℝ) t
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_sub_sub_cancel_right,
    Real.dist_eq]
  exact abs_bottBoundedScalar_dilation_sub_le s.property t.property x

end Bost.Amenable.HigsonKasparov

module

public import Bost.Amenable.HigsonKasparovBottEquivariance
public import Bost.Amenable.HigsonKasparovAffineHomotopy
public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.HigsonKasparovCalculusModulus

@[expose] public noncomputable section

open Set Filter Topology Metric Polynomial
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

def dilationMap (t : Ici (1:ℝ)) : CocompactMap ℝ ℝ where
  toFun x := (t:ℝ)⁻¹*x
  continuous_toFun := continuous_const.mul continuous_id
  cocompact_tendsto' :=
    (Homeomorph.mulLeft₀ (t:ℝ)⁻¹
      (inv_ne_zero (zero_lt_one.trans_le t.property).ne')).map_cocompact.le

def dilation (t : Ici (1:ℝ)) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,ℂ) where
  toFun f := f.comp (dilationMap t)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem dilation_apply (t : Ici (1:ℝ)) (f : C₀(ℝ,ℂ)) (x : ℝ) :
    dilation t f x = f ((t:ℝ)⁻¹*x) := rfl

theorem continuous_dilation (f : C₀(ℝ,ℂ)) : Continuous fun t : Ici (1:ℝ) => dilation t f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz := (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually
    (Metric.ball_mem_nhds 0 (show ε/4>0 by positivity))
  obtain ⟨K,hK,hKf⟩ := hasBasis_cocompact.eventually_iff.mp hz
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε/2) (by positivity)
  let M := (max R 0+1)*((a:ℝ)+1)
  have hM : 0 < M :=
    mul_pos (by positivity) (by linarith [show (1:ℝ) ≤ a from a.property])
  have hnear : ∀ᶠ t : Ici (1:ℝ) in 𝓝 a, dist (t:ℝ) a < min 1 (δ/M) :=
    continuous_subtype_val.continuousAt.eventually
      (Metric.ball_mem_nhds (a:ℝ) (lt_min zero_lt_one (div_pos hδ hM)))
  filter_upwards [hnear] with t ht
  have ht₁ : (1:ℝ) ≤ t := t.property
  have ha₁ : (1:ℝ) ≤ a := a.property
  have htpos : (0:ℝ) < t := zero_lt_one.trans_le ht₁
  have hapos : (0:ℝ) < a := zero_lt_one.trans_le ha₁
  have htle : (t:ℝ) ≤ a+1 := by
    have h := (abs_lt.mp (ht.trans_le (min_le_left _ _))).2
    linarith
  have hb (x : ℝ) : dist (dilation t f x) (dilation a f x) ≤ ε/2 := by
    rw [dilation_apply,dilation_apply]
    by_cases hx : M ≤ |x|
    · have hsmall (s : ℝ) (hs : 0 < s) (hsa : s ≤ a+1) : ‖f (s⁻¹*x)‖ < ε/4 := by
        have hn : s⁻¹*x ∉ K := by
          intro h
          have h₁ := hR _ h
          rw [norm_mul,norm_inv,Real.norm_of_nonneg hs.le,Real.norm_eq_abs,
            inv_mul_le_iff₀ hs] at h₁
          have h₂ : s*R ≤ (a+1)*max R 0 :=
            (mul_le_mul_of_nonneg_left (le_max_left R 0) hs.le).trans
              (mul_le_mul_of_nonneg_right hsa (le_max_right R 0))
          have h₃ : (a+1)*max R 0 < M := by
            dsimp only [M]
            nlinarith
          linarith
        have h := hKf hn
        rwa [dist_zero_right] at h
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans
        (by linarith [hsmall t htpos htle,hsmall a hapos (by linarith)])
    · refine (hδf ?_).le
      rw [Real.dist_eq,← sub_mul,abs_mul]
      have h₁ : |(t:ℝ)⁻¹-(a:ℝ)⁻¹| ≤ dist (t:ℝ) a := by
        rw [inv_sub_inv htpos.ne' hapos.ne',abs_div,abs_of_pos (mul_pos htpos hapos),
          Real.dist_eq,abs_sub_comm]
        exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ht₁ ha₁)
      have h₂ : dist (t:ℝ) a*M < δ :=
        (lt_div_iff₀ hM).mp (ht.trans_le (min_le_right _ _))
      exact (mul_le_mul h₁ (not_le.mp hx).le (abs_nonneg _) dist_nonneg).trans_lt h₂
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change dist (dilation t f).toBCF (dilation a f).toBCF ≤ ε/2
  exact (BoundedContinuousFunction.dist_le (by positivity)).mpr hb

theorem fiberAction_bottSpectralEval (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (x : StageSpace m) (a : ℂ × ℂ) :
    stageFiberAction u (bottSpectralEval x a) = bottSpectralEval (x.1,u x.2.1,u x.2.2) a := by
  obtain ⟨a,b⟩ := a
  have hr : bottRadius (x.1,u x.2.1,u x.2.2) = bottRadius x := by
    rw [bottRadius,bottRadius,u.norm_map,u.norm_map]
  have hT : stageFiberAction u (bottOp x) = bottOp (x.1,u x.2.1,u x.2.2) :=
    bottOp_coordinates_covariance u x
  have hs (c : ℝ) (T : SpinOps m) : stageFiberAction u (c • T) = c • stageFiberAction u T := by
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) c T,
      RCLike.real_smul_eq_coe_smul (K:=ℂ) c (stageFiberAction u T)]
    exact (stageFiberAction u).toAlgEquiv.toLinearEquiv.map_smul (c:ℂ) T
  have hc (z : ℂ) :
      stageFiberAction u (algebraMap ℂ (SpinOps m) z) = algebraMap ℂ (SpinOps m) z :=
    (stageFiberAction u).toAlgEquiv.commutes z
  rw [bottSpectralEval_apply,bottSpectralEval_apply,hr]
  split_ifs
  · exact hc b
  · simp only [positiveSpectralPart,map_add,map_mul,map_sub,map_one,hs,hT,hc]

theorem stageAffineFunction_bottFunction (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (f : C₀(ℝ,ℂ)) (x : StageSpace m) :
    stageAffineFunction u b (bottFunction f) x = bottFunction f (shiftBottStage b x) := by
  have hr : bottRadius (x.1,u.symm x.2.1,u.symm (x.2.2-b)) = bottRadius (shiftBottStage b x) := by
    rw [bottRadius,bottRadius,u.symm.norm_map,u.symm.norm_map]
    rfl
  change stageFiberAction u (bottSpectralEval (x.1,u.symm x.2.1,u.symm (x.2.2-b))
    (f (bottRadius (x.1,u.symm x.2.1,u.symm (x.2.2-b))),
      f (-bottRadius (x.1,u.symm x.2.1,u.symm (x.2.2-b))))) = _
  rw [fiberAction_bottSpectralEval,hr,u.apply_symm_apply,u.apply_symm_apply]
  rfl

theorem stageOfAffineIso_bottFunction_shift {n : ℕ} (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n)
    (f : C₀(ℝ,ℂ)) (x : StageSpace n) :
    stageOfAffineIso e (bottFunction f) x = bottFunction f (shiftBottStage (e 0) x) := by
  have he := dim_eq_of_affineIso e
  subst n
  rw [stageOfAffineIso_same,stageAffineFunction_bottFunction]

section Stages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finiteAffineTransition_bottFunction_zeroDim {P Q : FiniteAffineStage H}
    (h : P ≤ Q) (hP : finiteAffineDim H P = 0) (f : C₀(ℝ,ℂ)) (x : StageSpace (finiteAffineDim H Q)) :
    finiteAffineTransition h (bottFunction f) x =
      bottFunction f (shiftBottStage (finiteStageOffset h) x) := by
  let e := adaptedToStandardCoordinates P Q h
  change stageOfAffineIso e (stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P Q)
    (bottFunction f)) x = _
  rw [stageTransition_bottFunction_point _ _ hP,stageOfAffineIso_bottFunction_shift]
  rfl

end Stages

def boundedTransformSymbol (f : C₀(ℝ,ℂ)) (s : ℝ) : ℂ :=
  if s^2 < 1 then f (s/Real.sqrt (1-s^2)) else 0

theorem continuousOn_boundedTransformSymbol (f : C₀(ℝ,ℂ)) :
    ContinuousOn (boundedTransformSymbol f) (Icc (-1) 1) := by
  intro s hs
  by_cases h : s^2 < 1
  · apply ContinuousAt.continuousWithinAt
    have hsq : Real.sqrt (1-s^2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne'
    have hc : ContinuousAt (fun r : ℝ => f (r/Real.sqrt (1-r^2))) s :=
      (map_continuous f).continuousAt.comp (continuousAt_id.div
        ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt) hsq)
    have ho : {r : ℝ | r^2 < 1} ∈ 𝓝 s :=
      (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds h
    exact hc.congr (Filter.eventually_of_mem ho fun r hr => (ite_eq_left hr).symm)
  · have h₁ : s^2 = 1 :=
      le_antisymm ((sq_le_one_iff_abs_le_one s).mpr (abs_le.mpr hs)) (not_lt.mp h)
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hz := (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually
      (Metric.ball_mem_nhds 0 hε)
    obtain ⟨K,hK,hKf⟩ := hasBasis_cocompact.eventually_iff.mp hz
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    let c : ℝ := (max R 0)^2/(1+(max R 0)^2)
    have hc : c < 1 := (div_lt_one (by positivity)).mpr (lt_one_add _)
    have ho : {r : ℝ | c < r^2} ∈ 𝓝 s :=
      (isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds (show c < s^2 by rwa [h₁])
    filter_upwards [ho] with r hr
    have h0 : boundedTransformSymbol f s = 0 := ite_eq_right h
    rw [h0,boundedTransformSymbol]
    split_ifs with hr₁
    · have hpos : 0 < 1-r^2 := sub_pos.mpr hr₁
      have hn : r/Real.sqrt (1-r^2) ∉ K := by
        intro hk
        have h₂ := hR _ hk
        have h₃ := pow_le_pow_left₀ (norm_nonneg _) (h₂.trans (le_max_left R 0)) 2
        rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hpos.le,div_le_iff₀ hpos] at h₃
        have h₄ := (div_lt_iff₀ (by positivity : (0:ℝ) < 1+(max R 0)^2)).mp hr
        nlinarith
      exact hKf hn
    · rwa [dist_self]

theorem mul_add_one_sub_mul_neg {B : Type*} [Ring B] (p c : B) :
    p*c+(1-p)*(-c) = (p+p-1)*c := by noncomm_ring

theorem bottSpectralEval_normalized (x : StageSpace m) :
    bottSpectralEval x ((((bottWeight x)⁻¹*bottRadius x : ℝ) : ℂ),
      ((-((bottWeight x)⁻¹*bottRadius x) : ℝ) : ℂ)) = normalizedBott x := by
  rw [bottSpectralEval_apply,normalizedBott]
  split_ifs with h
  · have h₀ : bottOp x = 0 := norm_eq_zero.mp ((norm_bottOp x).trans h)
    simp only [h,h₀,mul_zero,neg_zero,Complex.ofReal_zero,map_zero]
    ext v
    simp
  · let c : ℂ := (((bottWeight x)⁻¹*bottRadius x : ℝ) : ℂ)
    let P := positiveSpectralPart (bottRadius x) (bottOp x)
    have h₁ : P*algebraMap ℂ (SpinOps m) c+
        (1-P)*algebraMap ℂ (SpinOps m) ((-((bottWeight x)⁻¹*bottRadius x) : ℝ) : ℂ) =
        (P+P-1)*algebraMap ℂ (SpinOps m) c := by
      rw [Complex.ofReal_neg,map_neg]
      change P*algebraMap ℂ (SpinOps m) c+(1-P)*(-algebraMap ℂ (SpinOps m) c) = _
      exact mul_add_one_sub_mul_neg P _
    have h₂ : P+P-1 = (bottRadius x)⁻¹ • bottOp x := by
      dsimp only [P,positiveSpectralPart]
      rw [← add_smul,add_halves,one_smul,add_sub_cancel_left]
    have h₃ : (bottRadius x)⁻¹*((bottWeight x)⁻¹*bottRadius x) = (bottWeight x)⁻¹ := by
      rw [mul_comm,mul_assoc,mul_inv_cancel₀ h,mul_one]
    change P*algebraMap ℂ (SpinOps m) c+(1-P)*_ = _
    rw [h₁,h₂,← Algebra.commutes,← Algebra.smul_def]
    change (((bottWeight x)⁻¹*bottRadius x : ℝ) : ℂ) • ((bottRadius x)⁻¹ • bottOp x) = _
    refine (RCLike.real_smul_eq_coe_smul (K:=ℂ) ((bottWeight x)⁻¹*bottRadius x)
      ((bottRadius x)⁻¹ • bottOp x)).symm.trans ?_
    exact (smul_smul _ _ _).trans
      (congrArg (fun a : ℝ => a • bottOp x) ((mul_comm _ _).trans h₃))

theorem norm_bottFunction_sub_aeval_le (f : C₀(ℝ,ℂ)) (p : ℂ[X]) {ε : ℝ}
    (hp : ∀ s ∈ Icc (-1:ℝ) 1, ‖boundedTransformSymbol f s-p.eval (s:ℂ)‖ ≤ ε)
    (x : StageSpace m) : ‖bottFunction f x-aeval (normalizedBott x) p‖ ≤ ε := by
  let r := bottRadius x
  let c := (bottWeight x)⁻¹
  have hw : bottWeight x^2 = 1+r^2 := Real.sq_sqrt (by positivity)
  have hc : 0 < c := inv_pos.mpr (bottWeight_pos x)
  have hc₁ : c^2*(1+r^2) = 1 := by
    rw [← hw,← mul_pow,inv_mul_cancel₀ (bottWeight_pos x).ne',one_pow]
  have hc₂ : 1-(c*r)^2 = c^2 := by linear_combination -hc₁
  have hlt : (c*r)^2 < 1 := by
    have h := pow_pos hc 2
    linarith
  have hsymb (y : ℝ) (hy : y^2 = r^2) : boundedTransformSymbol f (c*y) = f y := by
    have h₁ : (c*y)^2 = (c*r)^2 := by rw [mul_pow,mul_pow,hy]
    rw [boundedTransformSymbol,ite_eq_left (h₁.trans_lt hlt),h₁,hc₂,Real.sqrt_sq hc.le,
      mul_div_cancel_left₀ _ hc.ne']
  have hmem (y : ℝ) (hy : y^2 = r^2) : c*y ∈ Icc (-1:ℝ) 1 := by
    have h₁ : (c*y)^2 = (c*r)^2 := by rw [mul_pow,mul_pow,hy]
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (h₁.trans_lt hlt).le)
  have h₁ := hsymb r rfl
  have h₂ := hsymb (-r) (neg_sq r)
  have h₃ : boundedTransformSymbol f (-(c*r)) = f (-r) := by rwa [mul_neg] at h₂
  let z : ℂ × ℂ := (((c*r : ℝ) : ℂ),((-(c*r) : ℝ) : ℂ))
  have hz : bottSpectralEval x z = normalizedBott x := bottSpectralEval_normalized x
  have ha : aeval (normalizedBott x) p = bottSpectralEval x (aeval z p) := by
    rw [← hz]
    exact aeval_algHom_apply (bottSpectralEval x).toAlgHom z p
  have hfst : (aeval z p).1 = p.eval ((c*r : ℝ) : ℂ) :=
    (aeval_algHom_apply (AlgHom.fst ℂ ℂ ℂ) z p).symm
  have hsnd : (aeval z p).2 = p.eval ((-(c*r) : ℝ) : ℂ) :=
    (aeval_algHom_apply (AlgHom.snd ℂ ℂ ℂ) z p).symm
  rw [ha,bottFunction_apply,← map_sub]
  refine (NonUnitalStarAlgHom.norm_apply_le (bottSpectralEval x) _).trans ?_
  apply max_le
  · change ‖f r-(aeval z p).1‖ ≤ ε
    rw [hfst,← h₁]
    exact hp _ (hmem r rfl)
  · change ‖f (-r)-(aeval z p).2‖ ≤ ε
    rw [hsnd,← h₃,← mul_neg]
    exact hp _ (hmem (-r) (neg_sq r))

theorem exists_bottFunction_translation_modulus (f : C₀(ℝ,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (x : StageSpace m) (b : RealVec m), ‖b‖ ≤ δ →
      ‖bottFunction f (x.1,x.2.1,x.2.2+b)-bottFunction f x‖ ≤ ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near (boundedTransformSymbol f)
    (continuousOn_boundedTransformSymbol f) (show 0 < ε/4 by positivity)
  obtain ⟨L,hL,hLp⟩ := exists_aeval_lipschitz.{0} p zero_le_one
  refine ⟨ε/(4*(L+1)),by positivity,fun m x b hb => ?_⟩
  let y : StageSpace m := (x.1,x.2.1,x.2.2+b)
  have h₁ := norm_bottFunction_sub_aeval_le f p hp y
  have h₂ := norm_bottFunction_sub_aeval_le f p hp x
  have h₃ : ‖normalizedBott y-normalizedBott x‖ ≤ 2*‖b‖ :=
    ((bottTranslationDifference b).toBCF.norm_coe_le_norm x).trans
      (norm_bottTranslationDifference_le b)
  have h₄ : ‖aeval (normalizedBott y) p-aeval (normalizedBott x) p‖ ≤ ε/2 := by
    refine (hLp (SpinOps m) _ _ (norm_normalizedBott_le y) (norm_normalizedBott_le x)).trans ?_
    have h₅ : (L+1)*‖b‖ ≤ ε/4 := by
      have h := (le_div_iff₀ (show 0 < 4*(L+1) by positivity)).mp hb
      linarith
    refine (mul_le_mul_of_nonneg_left h₃ hL).trans ?_
    nlinarith [norm_nonneg b]
  have he : bottFunction f y-bottFunction f x =
      (bottFunction f y-aeval (normalizedBott y) p)+
      (aeval (normalizedBott y) p-aeval (normalizedBott x) p)-
      (bottFunction f x-aeval (normalizedBott x) p) := by abel
  change ‖bottFunction f y-bottFunction f x‖ ≤ ε
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h₆ := norm_add_le (bottFunction f y-aeval (normalizedBott y) p)
    (aeval (normalizedBott y) p-aeval (normalizedBott x) p)
  linarith

theorem bottFunction_dilation (t : Ici (1:ℝ)) (f : C₀(ℝ,ℂ)) (x : StageSpace m) :
    bottFunction (dilation t f) x = bottFunction f ((t:ℝ)⁻¹ • x) := by
  have ht : (0:ℝ) < (t:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le t.property)
  let c := (t:ℝ)⁻¹
  have hr : bottRadius (c • x) = c*bottRadius x := by
    apply (sq_eq_sq₀ (bottRadius_nonneg _) (mul_nonneg ht.le (bottRadius_nonneg _))).mp
    rw [mul_pow,bottRadius_sq,bottRadius_sq]
    change (c*x.1)^2+‖c • x.2.1‖^2+‖c • x.2.2‖^2 = _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le]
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
      inv_mul_cancel₀ (show c ≠ 0 from ht.ne'),one_mul]
  have hz : bottRadius (c • x) = 0 ↔ bottRadius x = 0 := by
    rw [hr,mul_eq_zero,or_iff_right (show c ≠ 0 from ht.ne')]
  rw [bottFunction_apply,bottFunction_apply,bottSpectralEval_apply,bottSpectralEval_apply,hP]
  change _ = if bottRadius (c • x) = 0 then _ else _
  simp only [hz]
  rw [hr,dilation_apply,dilation_apply,mul_neg]

theorem exists_bottFunction_dilation_modulus (f : C₀(ℝ,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : Ici (1:ℝ)) (m : ℕ) (b c : RealVec m), ‖b-c‖ ≤ δ*(t:ℝ) →
      ∀ D : Stage m, (∀ x, D x = bottFunction (dilation t f) (shiftBottStage c x)-
        bottFunction (dilation t f) (shiftBottStage b x)) → ‖D‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := exists_bottFunction_translation_modulus f hε
  refine ⟨δ,hδ,fun t m b c hb D hD => ?_⟩
  have ht : (0:ℝ) < t := zero_lt_one.trans_le t.property
  change ‖D.toBCF‖ ≤ ε
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro x
  change ‖D x‖ ≤ ε
  rw [hD,bottFunction_dilation,bottFunction_dilation]
  let d := (t:ℝ)⁻¹ • (b-c)
  let y := (t:ℝ)⁻¹ • shiftBottStage b x
  have hy : (t:ℝ)⁻¹ • shiftBottStage c x = (y.1,y.2.1,y.2.2+d) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (t:ℝ)⁻¹ • (x.2.2-c) = (t:ℝ)⁻¹ • (x.2.2-b)+(t:ℝ)⁻¹ • (b-c)
    rw [← smul_add,sub_add_sub_cancel]
  rw [hy]
  apply h
  rw [norm_smul,norm_inv,Real.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht,mul_comm (t:ℝ)]
  exact hb

section DilationStages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_finiteAffineTransition_dilation_modulus (f : C₀(ℝ,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P P' Q : FiniteAffineStage H) (h : P ≤ Q) (h' : P' ≤ Q),
      finiteAffineDim H P = 0 → finiteAffineDim H P' = 0 → ∀ t : Ici (1:ℝ),
      ‖finiteStageOffset h-finiteStageOffset h'‖ ≤ δ*(t:ℝ) →
      ‖finiteAffineTransition h' (bottFunction (dilation t f))-
        finiteAffineTransition h (bottFunction (dilation t f))‖ ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := exists_bottFunction_dilation_modulus f hε
  refine ⟨δ,hδ,fun P P' Q h h' hP hP' t hb => ?_⟩
  refine hm t _ (finiteStageOffset h) (finiteStageOffset h') hb _ fun x => ?_
  change finiteAffineTransition h' (bottFunction (dilation t f)) x-
    finiteAffineTransition h (bottFunction (dilation t f)) x = _
  rw [finiteAffineTransition_bottFunction_zeroDim h' hP',
    finiteAffineTransition_bottFunction_zeroDim h hP]

end DilationStages

section Morphism

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def dualDiracMorphism (t : Ici (1:ℝ)) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (hilbertStageInclude H (affineOriginStage H)).comp
    ((finiteBottMap (finiteAffineDim H (affineOriginStage H))).comp (dilation t))

theorem dualDiracMorphism_apply (t : Ici (1:ℝ)) (f : C₀(ℝ,ℂ)) :
    dualDiracMorphism H t f =
      hilbertStageInclude H (affineOriginStage H) (bottFunction (dilation t f)) := rfl

theorem norm_dualDiracMorphism_le (t : Ici (1:ℝ)) (f : C₀(ℝ,ℂ)) :
    ‖dualDiracMorphism H t f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (dualDiracMorphism H t) f

theorem continuous_dualDiracMorphism (f : C₀(ℝ,ℂ)) :
    Continuous fun t : Ici (1:ℝ) => dualDiracMorphism H t f :=
  (AddMonoidHomClass.continuous_of_bound ((hilbertStageInclude H (affineOriginStage H)).comp
    (finiteBottMap (finiteAffineDim H (affineOriginStage H)))) 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le _ a).trans_eq (one_mul _).symm).comp (continuous_dilation f)

variable {H} {G : Type*} [Group G] (A : AffineData H G)

omit A in
theorem exists_dualDiracMorphism_equivariance_modulus (f : C₀(ℝ,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : AffineData H G) (g : G) (t : Ici (1:ℝ)), ‖A.cocycle g‖ ≤ δ*(t:ℝ) →
      ‖hilbertAlgebraAction A g (dualDiracMorphism H t f)-dualDiracMorphism H t f‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := exists_finiteAffineTransition_dilation_modulus (H:=H) f hε
  refine ⟨δ,hδ,fun A g t hg => ?_⟩
  let P := affineOriginStage H
  let P' := finiteAffineMove A g P
  let Q := bottMoveStage A g
  have hP : finiteAffineDim H P = 0 := pointStage_dim 0
  have hP' : finiteAffineDim H P' = 0 := finiteAffineMove_pointStage_dim A g 0
  have hm : finiteAffineMoveAlgEquiv A g P (bottFunction (dilation t f)) =
      bottFunction (dilation t f) := finiteAffineMove_bottFunction_point A g 0 _
  have he : hilbertAlgebraAction A g (dualDiracMorphism H t f)-dualDiracMorphism H t f =
      hilbertStageInclude H Q
        (finiteAffineTransition (bottMoveStage_right A g) (bottFunction (dilation t f))-
          finiteAffineTransition (bottMoveStage_left A g) (bottFunction (dilation t f))) := by
    rw [dualDiracMorphism_apply,hilbertAlgebraAction_stage,hm,
      ← hilbertStageInclude_map H P' Q (bottMoveStage_right A g),
      ← hilbertStageInclude_map H P Q (bottMoveStage_left A g),← map_sub]
  rw [he,norm_hilbertStageInclude]
  refine h P P' Q (bottMoveStage_left A g) (bottMoveStage_right A g) hP hP' t ?_
  exact (bottMoveOffset_diff_norm A g).trans_le hg

theorem tendsto_dualDiracMorphism_equivariance (g : G) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun t : Ici (1:ℝ) =>
      hilbertAlgebraAction A g (dualDiracMorphism H t f)-dualDiracMorphism H t f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := exists_dualDiracMorphism_equivariance_modulus (H:=H) (G:=G) f (half_pos hε)
  filter_upwards [Ici_mem_atTop
    (⟨max 1 (‖A.cocycle g‖/δ),le_max_left _ _⟩ : Ici (1:ℝ))] with t ht
  rw [dist_zero_right]
  refine lt_of_le_of_lt (h A g t ?_) (half_lt_self hε)
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht)

variable [TopologicalSpace G] [IsTopologicalGroup G]

def dualDiracAsymptotic (hcocycle : Continuous A.cocycle) :
    Bost.Asymptotic.AsymptoticMorphism
      (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(ℝ,ℂ))
      (hilbertAlgebraAction A) where
  map t f := dualDiracMorphism H t f
  bounded f := ⟨‖f‖,fun t => norm_dualDiracMorphism_le H t f⟩
  continuous_time f := continuous_dualDiracMorphism H f
  equicontinuous_orbit := by
    rintro ⟨g₀,f₀⟩
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := exists_dualDiracMorphism_equivariance_modulus (H:=H) (G:=G) f₀
      (show 0 < ε/3 by positivity)
    have hc : Tendsto (fun p : G × C₀(ℝ,ℂ) => ‖A.cocycle (g₀⁻¹*p.1)‖) (𝓝 (g₀,f₀)) (𝓝 0) := by
      have hn : Continuous fun p : G × C₀(ℝ,ℂ) => ‖A.cocycle (g₀⁻¹*p.1)‖ :=
        (hcocycle.comp (continuous_const.mul continuous_fst)).norm
      have h := hn.tendsto (g₀,f₀)
      rwa [inv_mul_cancel,cocycle_one,norm_zero] at h
    have hf : ∀ᶠ p : G × C₀(ℝ,ℂ) in 𝓝 (g₀,f₀), dist p.2 f₀ < ε/3 :=
      (continuous_snd.tendsto (g₀,f₀)).eventually
        (Metric.ball_mem_nhds f₀ (show 0 < ε/3 by positivity))
    filter_upwards [hc.eventually (gt_mem_nhds hδ),hf] with p hp hpf
    intro t
    let α := hilbertAlgebraAction A
    let φ := dualDiracMorphism H t
    have h₁ : ‖α g₀ (φ f₀)-α p.1 (φ f₀)‖ ≤ ε/3 := by
      have he : α p.1 (φ f₀) = α g₀ (α (g₀⁻¹*p.1) (φ f₀)) := by
        rw [← α.mul_apply,mul_inv_cancel_left]
      rw [he,← map_sub,α.norm_toMonoidHom,norm_sub_rev]
      exact h A _ t (hp.le.trans (le_mul_of_one_le_right hδ.le t.property))
    have h₂ : ‖α p.1 (φ f₀)-α p.1 (φ p.2)‖ < ε/3 := by
      rw [← map_sub,α.norm_toMonoidHom,← map_sub]
      refine (NonUnitalStarAlgHom.norm_apply_le φ _).trans_lt ?_
      rwa [← dist_eq_norm,dist_comm]
    change dist (α g₀ (φ f₀)) (α p.1 (φ p.2)) < ε
    rw [dist_eq_norm,← sub_add_sub_cancel _ (α p.1 (φ f₀))]
    exact (norm_add_le _ _).trans_lt (by linarith)
  asymptotic_mul a b := by
    simp only [map_mul,sub_self]
    exact tendsto_const_nhds
  asymptotic_add a b := by
    simp only [map_add,add_sub_cancel_left,sub_self]
    exact tendsto_const_nhds
  asymptotic_smul c a := by
    simp only [map_smul,sub_self]
    exact tendsto_const_nhds
  asymptotic_star a := by
    simp only [map_star,sub_self]
    exact tendsto_const_nhds
  asymptotic_equivariant g f := by
    have h := (tendsto_dualDiracMorphism_equivariance A g f).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    exact neg_sub _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem dualDiracMorphism_equivariant_of_linear (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (t : Ici (1:ℝ)) (f : C₀(ℝ,ℂ)) :
    hilbertAlgebraAction A g (dualDiracMorphism H t f) = dualDiracMorphism H t f := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := exists_dualDiracMorphism_equivariance_modulus (H:=H) (G:=G) f hε
  rw [zero_add]
  refine h A g t ?_
  rw [h₀,norm_zero]
  exact mul_nonneg hδ.le (zero_le_one.trans t.property)

variable (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

def dualDiracHomotopyAsymptotic :
    Bost.Asymptotic.AsymptoticMorphism
      (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(ℝ,ℂ))
      (homotopyAction A hlinear hcocycle) where
  map t f := ContinuousMap.const I (dualDiracMorphism H t f)
  bounded f := ⟨‖f‖,fun t => (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    fun _ => norm_dualDiracMorphism_le H t f⟩
  continuous_time f := ContinuousMap.continuous_const'.comp (continuous_dualDiracMorphism H f)
  equicontinuous_orbit := by
    rintro ⟨g₀,f₀⟩
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := exists_dualDiracMorphism_equivariance_modulus (H:=H) (G:=G) f₀
      (show 0 < ε/4 by positivity)
    have hc : Tendsto (fun p : G × C₀(ℝ,ℂ) => ‖A.cocycle (g₀⁻¹*p.1)‖) (𝓝 (g₀,f₀)) (𝓝 0) := by
      have hn : Continuous fun p : G × C₀(ℝ,ℂ) => ‖A.cocycle (g₀⁻¹*p.1)‖ :=
        (hcocycle.comp (continuous_const.mul continuous_fst)).norm
      have h := hn.tendsto (g₀,f₀)
      rwa [inv_mul_cancel,cocycle_one,norm_zero] at h
    have hf : ∀ᶠ p : G × C₀(ℝ,ℂ) in 𝓝 (g₀,f₀), dist p.2 f₀ < ε/4 :=
      (continuous_snd.tendsto (g₀,f₀)).eventually
        (Metric.ball_mem_nhds f₀ (show 0 < ε/4 by positivity))
    filter_upwards [hc.eventually (gt_mem_nhds hδ),hf] with p hp hpf
    intro t
    let φ := dualDiracMorphism H t
    have hs (s : I) : dist (hilbertAlgebraAction (scaleCocycle A s.val) g₀ (φ f₀))
        (hilbertAlgebraAction (scaleCocycle A s.val) p.1 (φ p.2)) ≤ ε/2 := by
      let α := hilbertAlgebraAction (scaleCocycle A s.val)
      have h₁ : ‖α g₀ (φ f₀)-α p.1 (φ f₀)‖ ≤ ε/4 := by
        have he : α p.1 (φ f₀) = α g₀ (α (g₀⁻¹*p.1) (φ f₀)) := by
          rw [← α.mul_apply,mul_inv_cancel_left]
        rw [he,← map_sub,α.norm_toMonoidHom,norm_sub_rev]
        refine h (scaleCocycle A s.val) _ t ?_
        change ‖s.val • A.cocycle (g₀⁻¹*p.1)‖ ≤ _
        rw [norm_smul,Real.norm_of_nonneg s.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans
          (hp.le.trans (le_mul_of_one_le_right hδ.le t.property))
      have h₂ : ‖α p.1 (φ f₀)-α p.1 (φ p.2)‖ ≤ ε/4 := by
        rw [← map_sub,α.norm_toMonoidHom,← map_sub]
        refine (NonUnitalStarAlgHom.norm_apply_le φ _).trans (le_of_lt ?_)
        rwa [← dist_eq_norm,dist_comm]
      change dist (α g₀ (φ f₀)) (α p.1 (φ p.2)) ≤ ε/2
      rw [dist_eq_norm,← sub_add_sub_cancel _ (α p.1 (φ f₀))]
      exact (norm_add_le _ _).trans (by linarith)
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).mpr fun s => ?_) (half_lt_self hε)
    exact hs s
  asymptotic_mul a b := by
    have h (t : Ici (1:ℝ)) : ContinuousMap.const I (dualDiracMorphism H t (a*b))-
        ContinuousMap.const I (dualDiracMorphism H t a)*
          ContinuousMap.const I (dualDiracMorphism H t b) = 0 :=
      ContinuousMap.ext fun _ => sub_eq_zero.mpr (map_mul (dualDiracMorphism H t) a b)
    simp only [h]
    exact tendsto_const_nhds
  asymptotic_add a b := by
    have h (t : Ici (1:ℝ)) : ContinuousMap.const I (dualDiracMorphism H t (a+b))-
        ContinuousMap.const I (dualDiracMorphism H t a)-
          ContinuousMap.const I (dualDiracMorphism H t b) = 0 :=
      ContinuousMap.ext fun _ => by
        change dualDiracMorphism H t (a+b)-dualDiracMorphism H t a-dualDiracMorphism H t b = 0
        rw [map_add,add_sub_cancel_left,sub_self]
    simp only [h]
    exact tendsto_const_nhds
  asymptotic_smul c a := by
    have h (t : Ici (1:ℝ)) : ContinuousMap.const I (dualDiracMorphism H t (c • a))-
        c • ContinuousMap.const I (dualDiracMorphism H t a) = 0 :=
      ContinuousMap.ext fun _ => sub_eq_zero.mpr (map_smul (dualDiracMorphism H t) c a)
    simp only [h]
    exact tendsto_const_nhds
  asymptotic_star a := by
    have h (t : Ici (1:ℝ)) : ContinuousMap.const I (dualDiracMorphism H t (star a))-
        star (ContinuousMap.const I (dualDiracMorphism H t a)) = 0 :=
      ContinuousMap.ext fun _ => sub_eq_zero.mpr (map_star (dualDiracMorphism H t) a)
    simp only [h]
    exact tendsto_const_nhds
  asymptotic_equivariant g f := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := exists_dualDiracMorphism_equivariance_modulus (H:=H) (G:=G) f (half_pos hε)
    filter_upwards [Ici_mem_atTop
      (⟨max 1 (‖A.cocycle g‖/δ),le_max_left _ _⟩ : Ici (1:ℝ))] with t ht
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_) (half_lt_self hε)
    change ‖dualDiracMorphism H t f-
      hilbertAlgebraAction (scaleCocycle A s.val) g (dualDiracMorphism H t f)‖ ≤ ε/2
    rw [norm_sub_rev]
    refine h (scaleCocycle A s.val) g t ?_
    change ‖s.val • A.cocycle g‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg s.property.1,mul_comm δ]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans
      ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht))

end Morphism

end Bost.Amenable.HigsonKasparov

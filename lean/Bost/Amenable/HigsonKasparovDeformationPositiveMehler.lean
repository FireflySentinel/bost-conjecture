module

public import Bost.Amenable.HigsonKasparovGaussianHermite
public import Bost.Amenable.HigsonKasparovGaussianHeat
public import Bost.Amenable.HigsonKasparovGaussianDensity
public import Bost.Amenable.HigsonKasparovGaussianOddField
public import Bost.Amenable.HigsonKasparovSchrodingerSymmetry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {m : ℕ}

theorem dilationScale_ne_zero (a : Time) : (Real.sqrt (a:ℝ))⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_ne_zero'.mpr a.property.1)

def dilatedHermite (a : Time) (n : Fin m → ℕ) : Bost.Amenable.L2 m :=
  Schrodinger.dilation (Real.sqrt (a:ℝ))⁻¹ (dilationScale_ne_zero a) (hermDLp n)

def dilationConstant (m : ℕ) (a : Time) : ℝ := Real.sqrt (|(Real.sqrt (a:ℝ))⁻¹|^m)

theorem dilationConstant_ne_zero (a : Time) : dilationConstant m a ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (pow_pos (abs_pos.mpr (dilationScale_ne_zero a)) m)

def hermiteRepresentative (a : Time) (n : Fin m → ℕ) : RealVec m → ℂ :=
  fun z => (dilationConstant m a : ℂ)*(hermD n ((Real.sqrt (a:ℝ))⁻¹ • z) : ℂ)

theorem dilatedHermite_ae (a : Time) (n : Fin m → ℕ) :
    ⇑(dilatedHermite a n)=ᵐ[volume] hermiteRepresentative a n := by
  have h := (Schrodinger.quasiMeasurePreserving_smul (m:=m) (dilationScale_ne_zero a)).ae
    (memLp_hermD n).coeFn_toLp
  filter_upwards [Schrodinger.dilation_ae (dilationScale_ne_zero a) (hermDLp n),h] with z hz hn
  change (Schrodinger.dilation _ (dilationScale_ne_zero a) (hermDLp n) : RealVec m → ℂ) z=_
  rw [hz]
  exact congrArg ((dilationConstant m a : ℂ)*·) hn

theorem heatWidth_eq_scale_sq (a : Time) :
    heatWidth (a:ℝ)=(1/2)*((Real.sqrt (a:ℝ))⁻¹)^2 := by
  rw [heatWidth,inv_pow,Real.sq_sqrt a.property.1.le,mul_inv]
  ring

theorem translatedGaussian_dilation (a : Time) (x : RealVec m) :
    translatedGaussian (heatWidth (a:ℝ)) (heatWidth_pos a) x=
      (dilationConstant m a : ℂ)⁻¹ • Schrodinger.dilation (Real.sqrt (a:ℝ))⁻¹
        (dilationScale_ne_zero a)
        (translatedGaussian (1/2) (by norm_num) ((Real.sqrt (a:ℝ))⁻¹ • x)) := by
  refine Lp.ext ?_
  have h := (Schrodinger.quasiMeasurePreserving_smul (m:=m) (dilationScale_ne_zero a)).ae
    (translatedGaussian_ae (E:=RealVec m) (1/2) (by norm_num) ((Real.sqrt (a:ℝ))⁻¹ • x))
  filter_upwards [translatedGaussian_ae (E:=RealVec m) (heatWidth (a:ℝ)) (heatWidth_pos a) x,
    Lp.coeFn_smul (dilationConstant m a : ℂ)⁻¹ (Schrodinger.dilation (Real.sqrt (a:ℝ))⁻¹
      (dilationScale_ne_zero a)
      (translatedGaussian (1/2) (by norm_num) ((Real.sqrt (a:ℝ))⁻¹ • x))),
    Schrodinger.dilation_ae (dilationScale_ne_zero a)
      (translatedGaussian (E:=RealVec m) (1/2) (by norm_num) ((Real.sqrt (a:ℝ))⁻¹ • x)),h]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]
  have hc : (dilationConstant m a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dilationConstant_ne_zero a)
  change _=(dilationConstant m a : ℂ)⁻¹*((dilationConstant m a : ℂ)*_)
  rw [inv_mul_cancel_left₀ hc,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    heatWidth_eq_scale_sq]
  exact congrArg (fun t : ℝ => (Real.exp t : ℂ)) (by ring)

theorem inner_dilatedHermite_translatedGaussian (a : Time) (n : Fin m → ℕ) (x : RealVec m) :
    ⟪dilatedHermite a n,translatedGaussian (heatWidth (a:ℝ)) (heatWidth_pos a) x⟫_ℂ=
      (dilationConstant m a : ℂ)⁻¹*(hermiteMoment n ((Real.sqrt (a:ℝ))⁻¹ • x) : ℂ) := by
  rw [translatedGaussian_dilation,inner_smul_right,dilatedHermite,
    LinearIsometryEquiv.inner_map_map,inner_hermDLp_translatedGaussian]

def mehlerEigenvalue (a : Time) (n : Fin m → ℕ) : ℝ :=
  Real.exp (-((a:ℝ)*m))*(heatDecay (a:ℝ))^(∑ i,n i)

theorem spectralScale_heatDecay (a : Time) :
    gaussianSpectralScale (RealVec m) 1 (heatDecay (a:ℝ))=(Real.exp (-((a:ℝ)*m)) : ℂ) := by
  have h : (heatDecay (a:ℝ))^((m:ℝ)/2)=Real.exp (-((a:ℝ)*m)) := by
    rw [heatDecay,← Real.exp_mul]
    congr 1
    ring
  rw [gaussianSpectralScale,finrank_euclideanSpace_fin,div_one,← h,
    Complex.ofReal_cpow (heatDecay_mem a).1.le]
  push_cast
  rfl

theorem inner_mehlerSandwich_translated (a : Time) (n : Fin m → ℕ) (x : RealVec m) :
    ⟪dilatedHermite a n,mehlerSandwich (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
        (heatDecay_mem a) (translatedGaussian (heatWidth (a:ℝ)) (heatWidth_pos a) x)⟫_ℂ=
      (mehlerEigenvalue a n : ℂ)*⟪dilatedHermite a n,
        translatedGaussian (heatWidth (a:ℝ)) (heatWidth_pos a) x⟫_ℂ := by
  rw [mehlerSandwich_translate,inner_smul_right,inner_smul_right,
    inner_dilatedHermite_translatedGaussian,inner_dilatedHermite_translatedGaussian,
    spectralScale_heatDecay,gaussianHeatCoefficient,mehlerEigenvalue]
  have hs : (Real.sqrt (a:ℝ))⁻¹ • (heatDecay (a:ℝ) • x)=
      heatDecay (a:ℝ) • ((Real.sqrt (a:ℝ))⁻¹ • x) := smul_comm _ _ _
  have he : heatWidth (a:ℝ)*(1-(heatDecay (a:ℝ))^2)*‖x‖^2/2=
      (1-(heatDecay (a:ℝ))^2)*‖(Real.sqrt (a:ℝ))⁻¹ • x‖^2/4 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,heatWidth_eq_scale_sq]
    ring
  have hm : (Real.exp (-((1-(heatDecay (a:ℝ))^2)*‖(Real.sqrt (a:ℝ))⁻¹ • x‖^2/4)) : ℂ)*
      (hermiteMoment n (heatDecay (a:ℝ) • ((Real.sqrt (a:ℝ))⁻¹ • x)) : ℂ)=
      (heatDecay (a:ℝ) : ℂ)^(∑ i,n i)*(hermiteMoment n ((Real.sqrt (a:ℝ))⁻¹ • x) : ℂ) := by
    rw [← Complex.ofReal_mul,hermiteMoment_scale,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [hs,he,Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination (Real.exp (-((a:ℝ)*m)) : ℂ)*(dilationConstant m a : ℂ)⁻¹*hm

theorem inner_mehlerSandwich_dilatedHermite (a : Time) (n : Fin m → ℕ) (u : Bost.Amenable.L2 m) :
    ⟪dilatedHermite a n,mehlerSandwich (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
        (heatDecay_mem a) u⟫_ℂ=(mehlerEigenvalue a n : ℂ)*⟪dilatedHermite a n,u⟫_ℂ := by
  let c := heatWidth (a:ℝ)
  have hc : 0<c := heatWidth_pos a
  let U := finiteGaussianUnitary (E:=RealVec m) c hc
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  let f := (innerSL ℂ (dilatedHermite a n)).comp
    ((mehlerSandwich c (heatDecay (a:ℝ)) hc (heatDecay_mem a)).comp T)
  let g := (mehlerEigenvalue a n : ℂ) • ((innerSL ℂ (dilatedHermite a n)).comp T)
  have h : f=g := gaussianCLM_ext c hc fun x => by
    have hv : U (gaussianKernelVector c hc x)=coherentGaussian c hc x :=
      finiteGaussianUnitary_vector c hc x
    change ⟪dilatedHermite a n,mehlerSandwich c (heatDecay (a:ℝ)) hc (heatDecay_mem a)
      (U (gaussianKernelVector c hc x))⟫_ℂ=
      (mehlerEigenvalue a n : ℂ)*⟪dilatedHermite a n,U (gaussianKernelVector c hc x)⟫_ℂ
    rw [hv,coherentGaussian,map_smul,inner_smul_right,inner_smul_right,
      inner_mehlerSandwich_translated,mul_left_comm]
  have he := DFunLike.congr_fun h (U.symm u)
  change ⟪dilatedHermite a n,mehlerSandwich c (heatDecay (a:ℝ)) hc (heatDecay_mem a)
      (U (U.symm u))⟫_ℂ=(mehlerEigenvalue a n : ℂ)*⟪dilatedHermite a n,U (U.symm u)⟫_ℂ at he
  rwa [U.apply_symm_apply] at he

theorem mehlerSandwich_dilatedHermite (a : Time) (n : Fin m → ℕ) :
    mehlerSandwich (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a) (heatDecay_mem a)
      (dilatedHermite a n)=(mehlerEigenvalue a n : ℂ) • dilatedHermite a n := by
  let D := Schrodinger.dilation (m:=m) (Real.sqrt (a:ℝ))⁻¹ (dilationScale_ne_zero a)
  refine D.symm.injective ((hermBasis m).repr.injective (lp.ext (funext fun β => ?_)))
  have h (v : Bost.Amenable.L2 m) : (hermBasis m).repr (D.symm v) β=⟪dilatedHermite a β,v⟫_ℂ := by
    have hβ : hermBasis m β=hermDLp β := congrFun coe_hermBasis β
    rw [(hermBasis m).repr_apply_apply,hβ,← D.inner_map_map,D.apply_symm_apply]
    rfl
  rw [h,h,inner_mehlerSandwich_dilatedHermite,inner_smul_right]
  have ho : ⟪dilatedHermite a β,dilatedHermite a n⟫_ℂ=if β=n then 1 else 0 := by
    change ⟪D (hermDLp β),D (hermDLp n)⟫_ℂ=_
    rw [D.inner_map_map]
    exact (orthonormal_iff_ite.mp (orthonormal_hermDLp (d:=m))) β n
  rw [ho]
  by_cases hβ : β=n
  · rw [hβ]
  · rw [ite_eq_right hβ,mul_zero,mul_zero]

theorem positionValue_ae (a : Time) (L : RealVec m →L[ℝ] ℝ) (u : Bost.Amenable.L2 m) :
    ⇑(evaluationTime a (mehlerPositionLinearElement L) u)=ᵐ[volume] fun z =>
      (L z : ℂ)*(mehlerSandwich (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
        (heatDecay_mem a) u : RealVec m → ℂ) z := by
  have hf : multiplier (scaleFunction
      (gaussianC0 (E:=RealVec m) (heatMomentumRatio a) (heatMomentumRatio_pos a)).toBCF (a:ℝ))=
      multiplier (gaussianBounded (heatMomentumWidth a) (heatMomentumWidth_pos a).le) := by
    refine congrArg multiplier (BoundedContinuousFunction.ext fun x => ?_)
    rw [scaleFunction_apply,gaussianC0_toBCF,gaussianBounded_apply,gaussianBounded_apply,
      heatMomentumRatio,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have ht : (a:ℝ) ≠ 0 := a.property.1.ne'
    exact congrArg (fun t : ℝ => (Real.exp (-t) : ℂ)) (by field_simp)
  let M := mulOp (gaussianBounded (E:=RealVec m) (heatPositionWidth a)
    (heatPositionWidth_pos a).le)
  let P := multiplier (gaussianBounded (E:=RealVec m) (heatMomentumWidth a)
    (heatMomentumWidth_pos a).le)
  let K := mulOp (linearGaussianC0 L (heatPositionWidth a) (heatPositionWidth_pos a)).toBCF
  have h : evaluationTime a (mehlerPositionLinearElement L)=K*P*M := by
    change K*multiplier (scaleFunction
      (gaussianC0 (E:=RealVec m) (heatMomentumRatio a) (heatMomentumRatio_pos a)).toBCF (a:ℝ))*
      mulOp (gaussianC0 (E:=RealVec m) (heatPositionWidth a) (heatPositionWidth_pos a)).toBCF=_
    rw [hf,gaussianC0_toBCF]
  rw [h]
  change ⇑(K (P (M u)))=ᵐ[volume] fun z => (L z : ℂ)*(M (P (M u)) : RealVec m → ℂ) z
  filter_upwards [mulOp_ae (linearGaussianC0 L (heatPositionWidth a)
      (heatPositionWidth_pos a)).toBCF (P (M u)),
    mulOp_ae (gaussianBounded (E:=RealVec m) (heatPositionWidth a)
      (heatPositionWidth_pos a).le) (P (M u))] with z h₁ h₂
  rw [h₁,h₂,gaussianBounded_apply]
  change (linearGaussianC0 L (heatPositionWidth a) (heatPositionWidth_pos a) z : ℂ)*_=_
  rw [linearGaussianC0_apply,Complex.ofReal_mul,mul_assoc]

theorem ae_eq_fderiv_of_tendsto_shift (p : RealVec m) (g w : Bost.Amenable.L2 m)
    (G : RealVec m → ℂ) (hG : Differentiable ℝ G) (hg : ⇑g=ᵐ[volume] G)
    (h : Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • (shiftOp (s • p) g-g)) (𝓝[≠] (0:ℝ)) (𝓝 w)) :
    ⇑w=ᵐ[volume] fun z => fderiv ℝ G z p := by
  let s (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hs : Tendsto s atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => (show (0:ℝ)<s k by positivity).ne'⟩
  let F (k : ℕ) : Bost.Amenable.L2 m := ((s k : ℝ):ℂ)⁻¹ • (shiftOp (s k • p) g-g)
  have hF : Tendsto F atTop (𝓝 w) := h.comp hs
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hv : ∀ᵐ z : RealVec m,∀ k,F k z=((s k : ℝ):ℂ)⁻¹*(G (z+s k • p)-G z) := by
    refine ae_all_iff.mpr fun k => ?_
    have hq := (measurePreserving_add_right volume (s k • p)).quasiMeasurePreserving.ae hg
    filter_upwards [Lp.coeFn_smul ((s k : ℝ):ℂ)⁻¹ (shiftOp (s k • p) g-g),
      Lp.coeFn_sub (shiftOp (s k • p) g) g,shiftOp_ae (s k • p) g,hg,hq] with z h₁ h₂ h₃ h₄ h₅
    change (((s k : ℝ):ℂ)⁻¹ • (shiftOp (s k • p) g-g) : Bost.Amenable.L2 m) z=_
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,h₅,smul_eq_mul]
  filter_upwards [hae,hv] with z hz hz'
  have hd := ((hG z).hasFDerivAt.hasLineDerivAt p).tendsto_slope_zero
  have hl := (hd.comp hs).comp hns.tendsto_atTop
  refine tendsto_nhds_unique hz (hl.congr fun k => ?_)
  rw [hz' (ns k),← Complex.ofReal_inv]
  exact Complex.real_smul

theorem directionValue_ae (a : Time) (p : RealVec m) (n : Fin m → ℕ) :
    ⇑(evaluationTime a (mehlerDirectionalElement p) (dilatedHermite a n))=ᵐ[volume] fun z =>
      ((a:ℝ):ℂ)*((mehlerEigenvalue a n : ℂ)*fderiv ℝ (hermiteRepresentative a n) z p) := by
  let V := gaussianSandwichDerivative p (heatPositionWidth a) (heatMomentumWidth a)
    (heatPositionWidth_pos a) (heatMomentumWidth_pos a)
  have he : evaluationTime a (mehlerDirectionalElement p)=((a:ℝ):ℂ) • V :=
    mehlerDirectionalElement_positive p a
  let K := mehlerSandwich (E:=RealVec m) (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
    (heatDecay_mem a)
  let g := K (dilatedHermite a n)
  have ht := gaussianSandwichDerivative_tendsto p (heatPositionWidth a) (heatMomentumWidth a)
    (heatPositionWidth_pos a) (heatMomentumWidth_pos a)
  have hu : Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • (shiftOp (s • p) g-g)) (𝓝[≠] (0:ℝ))
      (𝓝 (V (dilatedHermite a n))) :=
    ((ContinuousLinearMap.apply ℂ (Bost.Amenable.L2 m) (dilatedHermite a n)).continuous.tendsto V).comp
      ht
  have hg : ⇑g=ᵐ[volume] fun z => (mehlerEigenvalue a n : ℂ)*hermiteRepresentative a n z := by
    have h₁ : g=(mehlerEigenvalue a n : ℂ) • dilatedHermite a n :=
      mehlerSandwich_dilatedHermite a n
    rw [h₁]
    filter_upwards [Lp.coeFn_smul (mehlerEigenvalue a n : ℂ) (dilatedHermite a n),
      dilatedHermite_ae a n] with z h₂ h₃
    rw [h₂,Pi.smul_apply,h₃,smul_eq_mul]
  have hd : Differentiable ℝ (hermiteRepresentative a n) := by
    have h : Differentiable ℝ (hermD n) :=
      (Schrodinger.contDiff_hermD n).differentiable (by simp)
    exact (Complex.ofRealCLM.differentiable.comp
      (h.comp (differentiable_id.const_smul (Real.sqrt (a:ℝ))⁻¹))).const_mul _
  have hw := ae_eq_fderiv_of_tendsto_shift p g _ _ (hd.const_mul (mehlerEigenvalue a n : ℂ)) hg hu
  rw [he]
  filter_upwards [Lp.coeFn_smul ((a:ℝ):ℂ) (V (dilatedHermite a n)),hw] with z h₁ h₂
  change (((a:ℝ):ℂ) • V (dilatedHermite a n) : Bost.Amenable.L2 m) z=_
  rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,fderiv_const_mul (hd z)]
  rfl

end Bost.Amenable.HigsonKasparov

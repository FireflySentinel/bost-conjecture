module

public import Bost.KK.Bott11.Plane.Fourier
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction InnerProductSpace FourierTransform SchwartzMap ContDiff
open MeasureTheory Filter ContinuousLinearMap LineDeriv FourierTransform

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

abbrev SC := 𝓢(Euc,ℂ)

def basisDir (j : Fin 2) : Euc := EuclideanSpace.basisFun (Fin 2) ℝ j

def deriv (j : Fin 2) (u : SC) : SC := ∂_{basisDir j} u

theorem deriv_apply (j : Fin 2) (u : SC) (x : Euc) : deriv j u x = fderiv ℝ u x (basisDir j) := SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _

theorem deriv_add (j : Fin 2) (u v : SC) : deriv j (u+v) = deriv j u+deriv j v := lineDerivOp_add _ _ _

theorem deriv_smul (j : Fin 2) (a : ℂ) (u : SC) : deriv j (a • u) = a • deriv j u := lineDerivOp_smul _ _ _

def unboundedSymbol (j : Fin 2) (x : Euc) : ℂ := (freq x j : ℂ)*Complex.I

theorem fourier_deriv (j : Fin 2) (u : SC) (x : Euc) : (𝓕 (deriv j u)) x = unboundedSymbol j x * (𝓕 u) x := by
  rw [deriv,SchwartzMap.fourier_lineDerivOp_eq]
  have h : (fun t : Euc => ⟪t,basisDir j⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip (basisDir j)).hasTemperateGrowth
  change (2 * (Real.pi:ℂ) * Complex.I) * (SchwartzMap.smulLeftCLM ℂ (fun t : Euc => ⟪t,basisDir j⟫_ℝ) (𝓕 u)) x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply h,real_inner_comm]
  change (2*(Real.pi:ℂ)*Complex.I)*(⟪EuclideanSpace.basisFun (Fin 2) ℝ j,x⟫_ℝ • (𝓕 u) x) = _
  rw [EuclideanSpace.basisFun_inner]
  simp [unboundedSymbol,freq_apply,RCLike.real_smul_eq_coe_mul]
  ring

def lapShift (a : ℝ) (u : SC) : SC := ((a^2:ℝ):ℂ) • u - ∑ j, deriv j (deriv j u)

theorem unboundedSymbol_sum_sq (x : Euc) : ∑ j, unboundedSymbol j x * unboundedSymbol j x = -(‖freq x‖^2 : ℝ) := by
  rw [← freq_sum_sq]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold unboundedSymbol
  rw [show (↑(freq x j):ℂ)*Complex.I*(↑(freq x j)*Complex.I) = (↑(freq x j):ℂ)^2*Complex.I^2 by ring,Complex.I_sq,← Complex.ofReal_pow]
  ring

theorem fourier_lapShift (a : ℝ) (u : SC) (x : Euc) : (𝓕 (lapShift a u)) x = (denom a x : ℂ)*(𝓕 u) x := by
  change (fourierCLM ℂ SC (lapShift a u)) x = _
  rw [lapShift,map_sub,map_smul,map_sum]
  simp only [fourierCLM_apply,sub_apply,smul_apply,smul_eq_mul,sum_apply,fourier_deriv]
  simp only [← mul_assoc,← Finset.sum_mul,unboundedSymbol_sum_sq,denom]
  push_cast
  ring

theorem qOp_lapShift (a : ℝ) (ha : 0 < a) (u : SC) : qOp a ha ((lapShift a u).toLp 2) = u.toLp 2 := by
  apply fourierEquiv.injective
  change fourierEquiv (multiplier (qSymbol a ha) ((lapShift a u).toLp 2)) = fourierEquiv (u.toLp 2)
  apply Lp.ext
  have he (v : SC) : fourierEquiv (v.toLp 2) = (𝓕 v).toLp 2 := SchwartzMap.toLp_fourier_eq v
  filter_upwards [multiplier_ae (qSymbol a ha) ((lapShift a u).toLp 2),(𝓕 (lapShift a u)).coeFn_toLp 2,(𝓕 u).coeFn_toLp 2] with x h h1 h2
  rw [h,he,he,h1,h2,fourier_lapShift]
  change qVal a x * ((denom a x:ℂ)*(𝓕 u) x) = _
  unfold qVal
  push_cast
  field_simp [show (denom a x:ℂ) ≠ 0 by exact_mod_cast (denom_pos ha x).ne']

theorem rOp_lapShift (a : ℝ) (ha : 0 < a) (j : Fin 2) (u : SC) : rOp a ha j ((lapShift a u).toLp 2) = (deriv j u).toLp 2 := by
  apply fourierEquiv.injective
  change fourierEquiv (multiplier (rSymbol a ha j) ((lapShift a u).toLp 2)) = fourierEquiv ((deriv j u).toLp 2)
  apply Lp.ext
  have he (v : SC) : fourierEquiv (v.toLp 2) = (𝓕 v).toLp 2 := SchwartzMap.toLp_fourier_eq v
  filter_upwards [multiplier_ae (rSymbol a ha j) ((lapShift a u).toLp 2),(𝓕 (lapShift a u)).coeFn_toLp 2,(𝓕 (deriv j u)).coeFn_toLp 2] with x h h1 h2
  rw [h,he,he,h1,h2,fourier_lapShift,fourier_deriv]
  change rVal a j x * ((denom a x:ℂ)*(𝓕 u) x) = _
  unfold rVal unboundedSymbol
  push_cast
  field_simp [show (denom a x:ℂ) ≠ 0 by exact_mod_cast (denom_pos ha x).ne']

theorem dense_lapShift (a : ℝ) (ha : 0 < a) : DenseRange (fun u : SC => (lapShift a u).toLp 2) := by
  let K : Set H := {v | ∃ g : Euc → ℂ, v =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hK : Dense K := Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  have hd : DenseRange (fun v : K => fourierEquiv.symm v.val) := fourierEquiv.symm.surjective.denseRange.comp (by simpa [DenseRange,Subtype.range_coe] using hK) fourierEquiv.symm.continuous
  apply hd.mono
  rintro v ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨g,hg,hgs,hgd⟩ := hv
  let w : Euc → ℂ := fun x => qVal a x*g x
  have hws : HasCompactSupport w := hgs.mono (Function.support_mul_subset_right _ _)
  have hq : ContDiff ℝ ∞ (qVal a) := by
    apply Complex.ofRealCLM.contDiff.comp
    apply contDiff_const.div _ (fun x => (denom_pos ha x).ne')
    have hfreq : ContDiff ℝ ∞ freq := by unfold freq; fun_prop
    exact contDiff_const.add (hfreq.norm_sq ℝ)
  let wS := hws.toSchwartzMap (hq.mul hgd)
  refine ⟨𝓕⁻ wS,?_⟩
  apply fourierEquiv.injective
  rw [fourierEquiv.apply_symm_apply]
  apply Lp.ext
  have he : fourierEquiv ((lapShift a (𝓕⁻ wS)).toLp 2) = (𝓕 (lapShift a (𝓕⁻ wS))).toLp 2 := SchwartzMap.toLp_fourier_eq _
  rw [he]
  filter_upwards [(𝓕 (lapShift a (𝓕⁻ wS))).coeFn_toLp 2,hg] with x h h'
  rw [h,h',fourier_lapShift,fourier_fourierInv_eq]
  change (denom a x:ℂ)*(qVal a x*g x) = g x
  unfold qVal
  push_cast
  field_simp [show (denom a x:ℂ) ≠ 0 by exact_mod_cast (denom_pos ha x).ne']

def secondVal (a : ℝ) (i j : Fin 2) (x : Euc) : ℂ := unboundedSymbol i x*rVal a j x

theorem secondVal_bound (a : ℝ) (ha : 0 < a) (i j : Fin 2) (x : Euc) : ‖secondVal a i j x‖ ≤ 1 := by
  simp only [secondVal,unboundedSymbol,rVal,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (denom_pos ha x)]
  rw [← mul_div_assoc,div_le_one (denom_pos ha x)]
  exact (mul_le_mul (freq_coord_bound x i) (freq_coord_bound x j) (abs_nonneg _) (norm_nonneg _)).trans (by unfold denom; nlinarith)

def secondSymbol (a : ℝ) (ha : 0 < a) (i j : Fin 2) : Euc →ᵇ ℂ := boundedOf (secondVal a i j)
  (((Complex.continuous_ofReal.comp (continuous_freq_apply i)).mul continuous_const).mul (rSymbol a ha j).continuous) 1 (secondVal_bound a ha i j)

def secondOp (a : ℝ) (ha : 0 < a) (i j : Fin 2) : H →L[ℂ] H := multiplier (secondSymbol a ha i j)

theorem secondOp_norm (a : ℝ) (ha : 0 < a) (i j : Fin 2) : ‖secondOp a ha i j‖ ≤ 1 :=
  (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le zero_le_one).2 (secondVal_bound a ha i j))

theorem rOp_deriv (a : ℝ) (ha : 0 < a) (i j : Fin 2) (u : SC) : rOp a ha j ((deriv i u).toLp 2) = secondOp a ha i j (u.toLp 2) := by
  apply fourierEquiv.injective
  change fourierEquiv (multiplier (rSymbol a ha j) ((deriv i u).toLp 2)) = fourierEquiv (multiplier (secondSymbol a ha i j) (u.toLp 2))
  apply Lp.ext
  have he (v : SC) : fourierEquiv (v.toLp 2) = (𝓕 v).toLp 2 := SchwartzMap.toLp_fourier_eq v
  filter_upwards [multiplier_ae (rSymbol a ha j) ((deriv i u).toLp 2),multiplier_ae (secondSymbol a ha i j) (u.toLp 2),(𝓕 (deriv i u)).coeFn_toLp 2,(𝓕 u).coeFn_toLp 2] with x h h' h1 h2
  rw [h,h',he,he,h1,h2,fourier_deriv]
  change rVal a j x*(unboundedSymbol i x*(𝓕 u) x) = secondVal a i j x * (𝓕 u) x
  unfold secondVal
  ring

end Bost.KK.Bott11.Plane

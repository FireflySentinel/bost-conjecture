module

public import Bost.Amenable.HigsonKasparovGaussianOddSymbols

@[expose] public noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped BoundedContinuousFunction InnerProductSpace

open Topology

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem norm_imaginary_exp_remainder (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I‖≤3*|x|^2 := by
  have hn : ‖(x:ℂ)*Complex.I‖=|x| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx : |x|≤1
  · exact (Complex.norm_exp_sub_one_sub_id_le (x:=(x:ℂ)*Complex.I) (hn.symm ▸ hx)).trans
      (by rw [hn]; nlinarith [sq_nonneg |x|])
  · have hr : 1≤|x| := le_of_lt (lt_of_not_ge hx)
    have hn₁ : ‖Complex.exp ((x:ℂ)*Complex.I)-1‖≤2 := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [Complex.norm_exp_ofReal_mul_I,norm_one]
      norm_num
    exact (norm_sub_le _ _).trans (by rw [hn]; nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg x)])

def momentumFunctional (p : E) : E →L[ℝ] ℝ := (2*Real.pi) • innerSL ℝ p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_eq_momentum (p x : E) (s : ℝ) :
    shiftCharacter (s • p) x=Complex.exp ((↑(s*momentumFunctional p x):ℂ)*Complex.I) := by
  rw [shiftCharacter,real_inner_smul_right,real_inner_comm p x]
  change Complex.exp ((↑(2*Real.pi*(s*⟪p,x⟫_ℝ)):ℂ)*Complex.I)=
    Complex.exp ((↑(s*((2*Real.pi)*⟪p,x⟫_ℝ)):ℂ)*Complex.I)
  exact congrArg (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_linear_sq_gaussian_le (L : E →L[ℝ] ℝ) (b : ℝ) (hb : 0<b) (x : E) :
    ‖L x‖^2*Real.exp (-(b*‖x‖^2))≤‖L‖^2/b := by
  apply (le_div_iff₀ hb).mpr
  have h₀ : ‖L x‖^2≤‖L‖^2*‖x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  have h₁ : (b*‖x‖^2)*Real.exp (-(b*‖x‖^2)) ≤ 1 := by
    calc
      _ ≤ Real.exp (b*‖x‖^2)*Real.exp (-(b*‖x‖^2)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (b*‖x‖^2)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ ≤ (‖L‖^2*‖x‖^2)*Real.exp (-(b*‖x‖^2))*b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le) hb.le
    _ = ‖L‖^2*((b*‖x‖^2)*Real.exp (-(b*‖x‖^2))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) h₁

def momentumDerivativeSymbol (p : E) (b : ℝ) (hb : 0<b) : E →ᵇ ℂ :=
  Complex.I • (linearGaussianC0 (momentumFunctional p) b hb).toBCF

def momentumDifferenceSymbol (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) : E →ᵇ ℂ :=
  ((s:ℂ)⁻¹) • ((shiftSymbol (s • p)-1)*gaussianBounded b hb.le)

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_momentumDifferenceSymbol_sub (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) (hs : s≠0) :
    ‖momentumDifferenceSymbol p b hb s-momentumDerivativeSymbol p b hb‖≤
      3*|s| *(‖momentumFunctional p‖^2/b) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  let L := momentumFunctional p
  let g := (Real.exp (-(b*‖x‖^2)) : ℂ)
  let z : ℂ := (↑(s*L x):ℂ)*Complex.I
  have h : (momentumDifferenceSymbol p b hb s-momentumDerivativeSymbol p b hb) x=
      (s:ℂ)⁻¹*(Complex.exp z-1-z)*g := by
    unfold momentumDifferenceSymbol momentumDerivativeSymbol
    simp only [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.coe_one,Pi.one_apply,smul_eq_mul,
      shiftSymbol_apply,shiftCharacter_eq_momentum,gaussianBounded_apply]
    change (s:ℂ)⁻¹*((Complex.exp z-1)*g)-Complex.I*linearGaussianC0 L b hb x=_
    rw [linearGaussianC0_apply]
    unfold z g
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs]
  rw [h,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |s|⁻¹*(3*|s*L x|^2)*‖g‖ := by
      gcongr
      exact norm_imaginary_exp_remainder (s*L x)
    _ = 3*|s| *(‖L x‖^2*Real.exp (-(b*‖x‖^2))) := by
      have hs' := (abs_pos.mpr hs).ne'
      rw [abs_mul,mul_pow,Real.norm_eq_abs,show ‖g‖=Real.exp (-(b*‖x‖^2)) by
        rw [show g=(Real.exp (-(b*‖x‖^2)) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]]
      field_simp [hs']
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_linear_sq_gaussian_le L b hb x) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
theorem momentumDifferenceSymbol_tendsto (p : E) (b : ℝ) (hb : 0<b) :
    Tendsto (momentumDifferenceSymbol p b hb) (𝓝[{(0:ℝ)}ᶜ] (0:ℝ)) (𝓝 (momentumDerivativeSymbol p b hb)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha : Tendsto (fun s : ℝ => |s|) (𝓝[{(0:ℝ)}ᶜ] (0:ℝ)) (𝓝 (|0|:ℝ)) :=
    continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := (ha.const_mul 3).mul_const
    (‖momentumFunctional p‖^2/b)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [abs_zero,mul_zero,zero_mul] using h)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact norm_momentumDifferenceSymbol_sub p b hb s (by simpa only [mem_compl_iff,mem_singleton_iff] using hs)

theorem momentumDifferenceOperator_tendsto (p : E) (b : ℝ) (hb : 0<b) :
    Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*multiplier (gaussianBounded b hb.le)))
      (𝓝[{(0:ℝ)}ᶜ] (0:ℝ)) (𝓝 (multiplier (momentumDerivativeSymbol p b hb))) := by
  have h := multiplierCLM.continuous.continuousAt.tendsto.comp (momentumDifferenceSymbol_tendsto p b hb)
  have he (s : ℝ) : multiplierCLM (momentumDifferenceSymbol p b hb s)=
      (s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*multiplier (gaussianBounded b hb.le)) := by
    rw [momentumDifferenceSymbol,map_smul]
    change (s:ℂ)⁻¹ • multiplier ((shiftSymbol (s • p)-1)*gaussianBounded b hb.le)=_
    rw [multiplier_mul]
    have hh : multiplier (shiftSymbol (s • p)-1)=shiftOp (s • p)-1 := by
      change multiplierCLM (shiftSymbol (s • p)-1)=_
      rw [map_sub]
      change multiplier (shiftSymbol (s • p))-multiplier 1=_
      rw [multiplier_shiftSymbol,multiplier_one]
    rw [hh]
  exact h.congr he

end Bost.Amenable.HigsonKasparov

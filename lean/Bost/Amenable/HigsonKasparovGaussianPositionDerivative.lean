module

public import Bost.Amenable.HigsonKasparovGaussianMomentumDerivative
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

theorem norm_sub_linear_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (hM : 0≤M) (hb : ∀ s, ‖f'' s‖≤M) (s : ℝ) :
    ‖f s-f 0-s*f' 0‖≤M*|s|^2 := by
  let S := Icc (-|s|) |s|
  let g (t : ℝ) := f t-t*f' 0
  have h (t : ℝ) (ht : t∈S) : HasDerivWithinAt g (f' t-f' 0) S t := by
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt (fun t => f t-t*f' 0) (f' t-f' 0) t
    simpa only [one_mul,id_eq,Pi.sub_def] using (hf t).sub ((hasDerivAt_id t).mul_const (f' 0))
  have hbound (t : ℝ) (ht : t∈S) : ‖f' t-f' 0‖≤M*|s| := by
    have ht' : |t|≤|s| := abs_le.mpr ht
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s:=univ) (x:=0) (y:=t) (fun u _ => (hf' u).hasDerivWithinAt)
      (fun u _ => hb u) convex_univ (mem_univ _) (mem_univ _)
    rw [sub_zero,Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left ht' hM)
  have h₀ : (0:ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hs : s ∈ S := abs_le.mp le_rfl
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h hbound (convex_Icc _ _) h₀ hs
  rw [sub_zero,Real.norm_eq_abs] at he
  unfold g at he
  rw [zero_mul,sub_zero,show f s-s*f' 0-f 0=f s-f 0-s*f' 0 by ring] at he
  simpa only [pow_two,mul_assoc,Real.norm_eq_abs] using he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianLine (b : ℝ) (p x : E) (s : ℝ) : ℝ := Real.exp (-(b*‖x+s • p‖^2))

def gaussianLineDerivative (b : ℝ) (p x : E) (s : ℝ) : ℝ :=
  (-2*b*⟪p,x+s • p⟫_ℝ)*gaussianLine b p x s

theorem hasDerivAt_gaussianLine (b : ℝ) (p x : E) (s : ℝ) :
    HasDerivAt (gaussianLine b p x) (gaussianLineDerivative b p x s) s := by
  have he (t : ℝ) : ‖x+t • p‖^2=‖x‖^2+2*t*⟪p,x⟫_ℝ+t^2*‖p‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm x p,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hf := ((hasDerivAt_const s (‖x‖^2)).add
    ((hasDerivAt_id s).const_mul 2 |>.mul_const ⟪p,x⟫_ℝ)).add
      ((hasDerivAt_pow 2 s).mul_const (‖p‖^2))
  have h := (hf.const_mul (-b)).exp
  unfold gaussianLine gaussianLineDerivative
  simp only [he,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  convert h using 1
  · funext t
    simp only [Pi.add_apply,id_eq]
    ring_nf
  · simp only [gaussianLine,he,Pi.add_apply,id_eq]
    push_cast
    ring_nf

theorem hasDerivAt_gaussianLineDerivative (b : ℝ) (p x : E) (s : ℝ) :
    HasDerivAt (gaussianLineDerivative b p x)
      ((-2*b*‖p‖^2+4*b^2*⟪p,x+s • p⟫_ℝ^2)*gaussianLine b p x s) s := by
  have hf : HasDerivAt (fun t : ℝ => ⟪p,x+t • p⟫_ℝ) (‖p‖^2) s := by
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simpa only [zero_add,one_mul,id_eq,Pi.add_def] using (hasDerivAt_const s ⟪p,x⟫_ℝ).add
      ((hasDerivAt_id s).mul_const (‖p‖^2))
  have h := (hf.const_mul (-2*b)).mul (hasDerivAt_gaussianLine b p x s)
  unfold gaussianLineDerivative at h ⊢
  convert h using 1
  ring

theorem norm_gaussianLineSecondDerivative_le (b : ℝ) (hb : 0<b) (p x : E) (s : ℝ) :
    ‖(-2*b*‖p‖^2+4*b^2*⟪p,x+s • p⟫_ℝ^2)*gaussianLine b p x s‖≤6*b*‖p‖^2 := by
  let y := x+s • p
  let L := innerSL ℝ p
  have hg : Real.exp (-(b*‖y‖^2))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (sq_nonneg _)))
  have hL : ‖L y‖^2*Real.exp (-(b*‖y‖^2))≤‖p‖^2/b := by
    simpa only [L,innerSL_apply_norm] using norm_linear_sq_gaussian_le L b hb y
  change ‖((-2*b)*‖p‖^2+4*b^2*(L y)^2)*Real.exp (-(b*‖y‖^2))‖≤_
  rw [add_mul]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖(-2*b)*‖p‖^2*Real.exp (-(b*‖y‖^2))‖≤2*b*‖p‖^2 := by
    rw [show (-2*b)*‖p‖^2*Real.exp (-(b*‖y‖^2)) = -(2*b*‖p‖^2*Real.exp (-(b*‖y‖^2))) by ring,
      norm_neg,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hg
  have h₂ : ‖4*b^2*(L y)^2*Real.exp (-(b*‖y‖^2))‖≤4*b*‖p‖^2 := by
    rw [Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs,sq_abs] at hL
    have h := mul_le_mul_of_nonneg_left hL (show 0≤4*b^2 by positivity)
    refine (show 4*b^2*(L y)^2*Real.exp (-(b*‖y‖^2))≤4*b^2*(‖p‖^2/b) by
      simpa only [mul_assoc] using h).trans_eq ?_
    field_simp [hb.ne']
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem norm_gaussianLine_remainder (b : ℝ) (hb : 0<b) (p x : E) (s : ℝ) :
    ‖gaussianLine b p x s-gaussianLine b p x 0-s*gaussianLineDerivative b p x 0‖≤
      6*b*‖p‖^2*|s|^2 :=
  norm_sub_linear_le_of_hasDerivAt (hasDerivAt_gaussianLine b p x) (hasDerivAt_gaussianLineDerivative b p x)
    (by positivity) (norm_gaussianLineSecondDerivative_le b hb p x) s

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def positionDerivativeSymbol (p : E) (b : ℝ) (hb : 0<b) : E →ᵇ ℂ :=
  (↑(-2*b) : ℂ) • (linearGaussianC0 (innerSL ℝ p) b hb).toBCF

def positionShiftSymbol (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) : E →ᵇ ℂ :=
  pullBounded ⟨fun x => x+s • p,continuous_id.add continuous_const⟩ (gaussianBounded b hb.le)

def positionDifferenceSymbol (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) : E →ᵇ ℂ :=
  (s:ℂ)⁻¹ • (positionShiftSymbol p b hb s-gaussianBounded b hb.le)

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_positionDifferenceSymbol_sub (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) (hs : s≠0) :
    ‖positionDifferenceSymbol p b hb s-positionDerivativeSymbol p b hb‖≤6*b*‖p‖^2*|s| := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  have h : (positionDifferenceSymbol p b hb s-positionDerivativeSymbol p b hb) x=
      (↑(s⁻¹*(gaussianLine b p x s-gaussianLine b p x 0-s*gaussianLineDerivative b p x 0)) : ℂ) := by
    unfold positionDifferenceSymbol positionDerivativeSymbol
    rw [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,smul_eq_mul,BoundedContinuousFunction.sub_apply]
    change (s:ℂ)⁻¹*(gaussianBounded b hb.le (x+s • p)-gaussianBounded b hb.le x)-
      (↑(-2*b):ℂ)*linearGaussianC0 (innerSL ℝ p) b hb x = _
    rw [gaussianBounded_apply,gaussianBounded_apply,linearGaussianC0_apply]
    unfold gaussianLineDerivative
    unfold gaussianLine
    rw [zero_smul,add_zero,innerSL_apply_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs]
  rw [h,Complex.norm_real,norm_mul,norm_inv,Real.norm_eq_abs]
  calc
    _ ≤ |s|⁻¹*(6*b*‖p‖^2*|s|^2) :=
      mul_le_mul_of_nonneg_left (norm_gaussianLine_remainder b hb p x s) (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by
      have hne := (abs_pos.mpr hs).ne'
      field_simp [hne]

omit [MeasurableSpace E] [BorelSpace E] in
theorem positionDifferenceSymbol_tendsto (p : E) (b : ℝ) (hb : 0<b) :
    Tendsto (positionDifferenceSymbol p b hb) (𝓝[≠] (0:ℝ)) (𝓝 (positionDerivativeSymbol p b hb)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha : Tendsto (fun s : ℝ => |s|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [abs_zero] using continuous_abs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [mul_zero] using ha.const_mul (6*b*‖p‖^2))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact norm_positionDifferenceSymbol_sub p b hb s (by simpa only [mem_compl_iff,mem_singleton_iff] using hs)

theorem shiftOp_gaussianPosition (p : E) (b : ℝ) (hb : 0<b) (s : ℝ) :
    shiftOp (s • p)*mulOp (gaussianBounded b hb.le)=mulOp (positionShiftSymbol p b hb s)*shiftOp (s • p) := by
  exact pullOp_mulOp ⟨fun x => x+s • p,continuous_id.add continuous_const⟩
    (measurePreserving_add_right volume (s • p)) (gaussianBounded b hb.le)

theorem shiftOp_gaussianMomentum_tendsto (p : E) (b : ℝ) (hb : 0<b) :
    Tendsto (fun s : ℝ => shiftOp (s • p)*multiplier (gaussianBounded b hb.le)) (𝓝[≠] (0:ℝ))
      (𝓝 (multiplier (gaussianBounded b hb.le))) := by
  let P := multiplier (gaussianBounded (E:=E) b hb.le)
  have hs : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
  have h := hs.smul (momentumDifferenceOperator_tendsto p b hb)
  have hd : Tendsto (fun s : ℝ => shiftOp (s • p)*P-P) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hz : (0:ℂ) • multiplier (momentumDerivativeSymbol p b hb)=(0:Operators E) :=
      ContinuousLinearMap.ext fun _ => zero_smul ℂ _
    have h' : Tendsto (fun s : ℝ => (s:ℂ) • ((s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*P)))
        (𝓝[{(0:ℝ)}ᶜ] (0:ℝ)) (𝓝 0) := by
      convert h using 2
      exact hz.symm
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr
      (by simpa only [mem_compl_iff,mem_singleton_iff] using hs)
    change (s:ℂ) • ((s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*P))=shiftOp (s • p)*P-P
    rw [smul_smul,mul_inv_cancel₀ hs',one_smul,sub_mul,one_mul]
  have h := hd.add (tendsto_const_nhds (x:=P))
  simpa only [sub_add_cancel,zero_add] using h

def gaussianSandwichDerivative (p : E) (b a : ℝ) (hb : 0<b) (ha : 0<a) : Operators E :=
  let M := mulOp (gaussianBounded b hb.le)
  let P := multiplier (gaussianBounded a ha.le)
  (mulOp (positionDerivativeSymbol p b hb)*P + M*multiplier (momentumDerivativeSymbol p a ha))*M

theorem gaussianSandwichDerivative_tendsto (p : E) (b a : ℝ) (hb : 0<b) (ha : 0<a) :
    let M := mulOp (gaussianBounded b hb.le)
    let P := multiplier (gaussianBounded a ha.le)
    Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*(M*P*M))) (𝓝[≠] (0:ℝ))
      (𝓝 (gaussianSandwichDerivative p b a hb ha)) := by
  let M := mulOp (gaussianBounded (E:=E) b hb.le)
  let P := multiplier (gaussianBounded (E:=E) a ha.le)
  let D (s : ℝ) := mulOpCLM (positionDifferenceSymbol p b hb s)
  let R (s : ℝ) := (s:ℂ)⁻¹ • ((shiftOp (s • p)-1)*P)
  have hD := mulOpCLM.continuous.continuousAt.tendsto.comp (positionDifferenceSymbol_tendsto p b hb)
  have hP := shiftOp_gaussianMomentum_tendsto p a ha
  have hR := momentumDifferenceOperator_tendsto p a ha
  have h : Tendsto (fun s : ℝ => (D s*(shiftOp (s • p)*P)+M*R s)*M) (𝓝[≠] (0:ℝ))
      (𝓝 (gaussianSandwichDerivative p b a hb ha)) :=
    (((hD.mul hP).add (tendsto_const_nhds.mul hR)).mul tendsto_const_nhds)
  apply h.congr'
  exact Eventually.of_forall fun s => by
    let V := shiftOp (s • p)
    let M' := mulOp (positionShiftSymbol p b hb s)
    have hcov : V*M=M'*V := shiftOp_gaussianPosition p b hb s
    have hD' : D s=(s:ℂ)⁻¹ • (M'-M) := by
      unfold D positionDifferenceSymbol
      rw [map_smul,map_sub]
      rfl
    change (D s*(V*P)+M*((s:ℂ)⁻¹ • ((V-1)*P)))*M = (s:ℂ)⁻¹ • ((V-1)*(M*P*M))
    have key : (M'-M)*(V*P)+M*((V-1)*P)=(V-1)*(M*P) := by
      calc
        _ = M'*V*P-M*P := by
          simp only [sub_mul,mul_sub,one_mul,mul_assoc]
          abel
        _ = _ := by
          rw [← hcov]
          simp only [sub_mul,one_mul,mul_assoc]
    have e : D s*(V*P)+M*((s:ℂ)⁻¹ • ((V-1)*P))=(s:ℂ)⁻¹ • ((V-1)*(M*P)) := by
      rw [← key,hD',smul_mul_assoc,mul_smul_comm]
      exact (smul_add _ _ _).symm
    rw [e,smul_mul_assoc]
    simp only [mul_assoc]

end Bost.Amenable.HigsonKasparov

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

noncomputable section
open Set Filter Topology Real

namespace Bost.Asymptotic

def quarterContour : Set ℂ :=
  {w | (0 ≤ w.re ∧ w.re ≤ 1) ∧ (0 ≤ w.im ∧ w.im ≤ 1) ∧
    w.re * w.im * (w.re ^ 2 + w.im ^ 2 - 1) = 0}

theorem isClosed_quarterContour : IsClosed quarterContour := by
  refine ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    (((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)).inter
      (isClosed_eq ?_ continuous_const))
  exact (Complex.continuous_re.mul Complex.continuous_im).mul
    (((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).sub continuous_const)

theorem exists_windingAngle : ∃ θ : ℂ → ℝ, Continuous θ ∧ ∀ w ∈ quarterContour,
    (w.im = 0 → θ w = 2 * arccos w.re) ∧ (w.re = 0 → θ w = π + 2 * arcsin w.im) ∧
      (w.re ^ 2 + w.im ^ 2 = 1 → θ w = 2 * π * (1 - w.re)) := by
  let S₁ : Set ℂ := quarterContour ∩ {w | w.im = 0}
  let S₂ : Set ℂ := quarterContour ∩ {w | w.re = 0}
  let S₃ : Set ℂ := quarterContour ∩ {w | w.re ^ 2 + w.im ^ 2 = 1}
  let θ₀ (w : ℂ) : ℝ :=
    if w.im = 0 then 2 * arccos w.re else
      if w.re = 0 then π + 2 * arcsin w.im else 2 * π * (1 - w.re)
  have h₁ (w : ℂ) (hw : w ∈ S₁) : θ₀ w = 2 * arccos w.re := ite_eq_left hw.2
  have h₂ (w : ℂ) (hw : w ∈ S₂) : θ₀ w = π + 2 * arcsin w.im := by
    have hr : w.re = 0 := hw.2
    by_cases hi : w.im = 0
    · rw [h₁ w ⟨hw.1, hi⟩, hr, hi, arccos_zero, arcsin_zero]
      ring
    · change (if w.im = 0 then _ else if w.re = 0 then _ else _) = _
      rw [ite_eq_right hi, ite_eq_left hr]
  have h₃ (w : ℂ) (hw : w ∈ S₃) : θ₀ w = 2 * π * (1 - w.re) := by
    have hs : w.re ^ 2 + w.im ^ 2 = 1 := hw.2
    by_cases hi : w.im = 0
    · have hr : w.re = 1 := by
        rw [hi] at hs
        have h0 := hw.1.1.1
        nlinarith
      rw [h₁ w ⟨hw.1, hi⟩, hr, arccos_one]
      ring
    by_cases hr : w.re = 0
    · have hi1 : w.im = 1 := by
        rw [hr] at hs
        have h0 := hw.1.2.1.1
        nlinarith
      rw [h₂ w ⟨hw.1, hr⟩, hr, hi1, arcsin_one]
      ring
    change (if w.im = 0 then _ else if w.re = 0 then _ else _) = _
    rw [ite_eq_right hi, ite_eq_right hr]
  have hc₁ : ContinuousOn θ₀ S₁ :=
    (Continuous.continuousOn (continuous_const.mul
      (continuous_arccos.comp Complex.continuous_re))).congr h₁
  have hc₂ : ContinuousOn θ₀ S₂ :=
    (Continuous.continuousOn (continuous_const.add (continuous_const.mul
      (continuous_arcsin.comp Complex.continuous_im)))).congr h₂
  have hc₃ : ContinuousOn θ₀ S₃ :=
    (Continuous.continuousOn (continuous_const.mul
      (continuous_const.sub Complex.continuous_re))).congr h₃
  have hS₁ : IsClosed S₁ :=
    isClosed_quarterContour.inter (isClosed_eq Complex.continuous_im continuous_const)
  have hS₂ : IsClosed S₂ :=
    isClosed_quarterContour.inter (isClosed_eq Complex.continuous_re continuous_const)
  have hS₃ : IsClosed S₃ :=
    isClosed_quarterContour.inter (isClosed_eq
      ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)) continuous_const)
  have hcover : quarterContour = S₁ ∪ S₂ ∪ S₃ := by
    refine Subset.antisymm (fun w hw => ?_)
      (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
    rcases mul_eq_zero.mp hw.2.2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (Or.inr ⟨hw, h⟩)
      · exact Or.inl (Or.inl ⟨hw, h⟩)
    · exact Or.inr ⟨hw, sub_eq_zero.mp h⟩
  have hc : ContinuousOn θ₀ quarterContour := by
    rw [hcover]
    exact (hc₁.union_of_isClosed hc₂ hS₁ hS₂).union_of_isClosed hc₃ (hS₁.union hS₂) hS₃
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_quarterContour
    ⟨quarterContour.domRestrict θ₀, hc.domRestrict⟩
  have hGe (w : ℂ) (hw : w ∈ quarterContour) : G w = θ₀ w :=
    congrArg (fun F : C(quarterContour, ℝ) => F ⟨w, hw⟩) hG
  refine ⟨G, G.continuous, fun w hw => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [hGe w hw, h₁ w ⟨hw, h⟩]
  · rw [hGe w hw, h₂ w ⟨hw, h⟩]
  · rw [hGe w hw, h₃ w ⟨hw, h⟩]

def phaseQuotient (t : ℝ) : ℂ :=
  -dslope (fun s : ℝ => Complex.exp (-(2 * π * Complex.I * s))) 1 t / (1 + t)

theorem continuousOn_phaseQuotient : ContinuousOn phaseQuotient (Icc (0 : ℝ) 1) := by
  have hd : Differentiable ℝ fun s : ℝ => Complex.exp (-(2 * π * Complex.I * s)) := by
    have h : Differentiable ℝ fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.differentiable
    fun_prop
  have hc : Continuous (dslope (fun s : ℝ => Complex.exp (-(2 * π * Complex.I * s))) 1) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases ht : t = 1
    · subst ht
      exact continuousAt_dslope_same.mpr (hd 1)
    · exact (continuousAt_dslope_of_ne ht).mpr (hd t).continuousAt
  refine (hc.neg.continuousOn).div
    (Continuous.continuousOn (continuous_const.add Complex.continuous_ofReal)) fun t ht h => ?_
  have h' : (1 : ℝ) + t = 0 := by exact_mod_cast h
  linarith [ht.1]

theorem phaseQuotient_mul (t : ℝ) (ht : -1 < t) :
    phaseQuotient t * (1 - (t : ℂ) ^ 2) = Complex.exp (-(2 * π * Complex.I * t)) - 1 := by
  have h1 : (1 : ℂ) + t ≠ 0 := by
    intro h
    have h' : (1 : ℝ) + t = 0 := by exact_mod_cast h
    linarith
  have h := sub_smul_dslope (fun s : ℝ => Complex.exp (-(2 * π * Complex.I * s))) 1 t
  have he : Complex.exp (-(2 * π * Complex.I * ((1 : ℝ) : ℂ))) = 1 := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [he, Complex.real_smul] at h
  push_cast at h
  rw [← h, phaseQuotient, div_mul_eq_mul_div, div_eq_iff h1]
  ring

theorem phaseQuotient_zero : phaseQuotient 0 = 0 := by
  have h := phaseQuotient_mul 0 (by norm_num)
  rwa [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, sub_self,
    zero_pow two_ne_zero, sub_zero, mul_one] at h

def contourMap (w : ℂ) : ℂ :=
  2 * ((w.re : ℂ) * (w.re : ℂ)) + 2 * ((w.im : ℂ) * (w.im : ℂ)) - 1 -
    (2 * Complex.I) * ((w.re : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ) -
      (w.im : ℂ) * (Real.sqrt (1 - w.im ^ 2) : ℂ))

def productPhase (w : ℂ) : ℂ := phaseQuotient (projIcc (0 : ℝ) 1 zero_le_one w.re)

theorem continuous_productPhase : Continuous productPhase :=
  continuousOn_phaseQuotient.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp Complex.continuous_re))
    fun w => (projIcc (0 : ℝ) 1 zero_le_one w.re).property

theorem productPhase_of_mem (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    productPhase w = phaseQuotient w.re := by
  change phaseQuotient (projIcc (0 : ℝ) 1 zero_le_one w.re) = _
  rw [projIcc_of_mem zero_le_one (show w.re ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩)]

theorem continuous_contourMap : Continuous contourMap := by
  have hre : Continuous fun w : ℂ => (w.re : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re
  have him : Continuous fun w : ℂ => (w.im : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_im
  have h1 : Continuous fun w : ℂ => (Real.sqrt (1 - w.re ^ 2) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (Complex.continuous_re.pow 2)).sqrt
  have h2 : Continuous fun w : ℂ => (Real.sqrt (1 - w.im ^ 2) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (Complex.continuous_im.pow 2)).sqrt
  exact (((continuous_const.mul (hre.mul hre)).add (continuous_const.mul (him.mul him))).sub
    continuous_const).sub (continuous_const.mul ((hre.mul h1).sub (him.mul h2)))

theorem star_contourMap_mul {w : ℂ} (hw : w ∈ quarterContour) :
    star (contourMap w) * contourMap w = 1 := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab⟩ := hw
  unfold contourMap
  set a := w.re
  set b := w.im
  have hsa : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsb : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  let R : ℝ := 2 * (a * a) + 2 * (b * b) - 1
  let J : ℝ := 2 * (a * Real.sqrt (1 - a ^ 2) - b * Real.sqrt (1 - b ^ 2))
  have hg : (2 * ((a : ℂ) * (a : ℂ)) + 2 * ((b : ℂ) * (b : ℂ)) - 1 -
      (2 * Complex.I) * ((a : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) -
        (b : ℂ) * (Real.sqrt (1 - b ^ 2) : ℂ))) = (R : ℂ) - (J : ℂ) * Complex.I := by
    simp only [R, J]
    push_cast
    ring
  have hRJ : R ^ 2 + J ^ 2 = 1 := by
    rcases mul_eq_zero.mp hab with h | h
    · rcases mul_eq_zero.mp h with h | h
      · simp only [R, J, h] at hsb ⊢
        linear_combination (4 * b ^ 2) * hsb
      · simp only [R, J, h] at hsa ⊢
        linear_combination (4 * a ^ 2) * hsa
    · have h' : a ^ 2 + b ^ 2 = 1 := sub_eq_zero.mp h
      have e1 : Real.sqrt (1 - a ^ 2) = b := by
        rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb0]
      have e2 : Real.sqrt (1 - b ^ 2) = a := by
        rw [show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha0]
      have e3 : R = 1 := by
        change 2 * (a * a) + 2 * (b * b) - 1 = 1
        nlinarith
      have e4 : J = 0 := by
        change 2 * (a * Real.sqrt (1 - a ^ 2) - b * Real.sqrt (1 - b ^ 2)) = 0
        rw [e1, e2]
        ring
      rw [e3, e4]
      ring
  rw [hg, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  have h : ((R : ℂ) - (J : ℂ) * -Complex.I) * ((R : ℂ) - (J : ℂ) * Complex.I) =
      ((R ^ 2 + J ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(J : ℂ) ^ 2) * Complex.I_mul_I
  rw [h, hRJ, Complex.ofReal_one]

theorem exp_arccos_mul_I {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    Complex.exp (Complex.I * (arccos t : ℂ)) = (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arccos ht0 ht1,
    sin_arccos]

theorem phase_eq_on_imaginary {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {θ : ℝ}
    (hθ : θ = π + 2 * arcsin b) :
    (1 : ℂ) = (2 * ((b : ℂ) * b) - 1 - 2 * Complex.I * (0 - (b : ℂ) * (Real.sqrt (1 - b ^ 2) : ℂ))) *
      Complex.exp (Complex.I * (θ : ℂ)) := by
  have hs : (Real.sqrt (1 - b ^ 2) : ℂ) ^ 2 = 1 - (b : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
    push_cast
    ring
  have he : Complex.exp (Complex.I * (arcsin b : ℂ)) =
      (Real.sqrt (1 - b ^ 2) : ℂ) + (b : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      sin_arcsin (by linarith) hb1, cos_arcsin]
  set r := (Real.sqrt (1 - b ^ 2) : ℂ)
  have e : Complex.exp (Complex.I * (θ : ℂ)) = -(r + (b : ℂ) * Complex.I) ^ 2 := by
    rw [hθ]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I,
      show Complex.I * (2 * (arcsin b : ℂ)) =
        Complex.I * (arcsin b : ℂ) + Complex.I * (arcsin b : ℂ) by ring, Complex.exp_add, he]
    ring
  have h1 : (r - (b : ℂ) * Complex.I) * (r + (b : ℂ) * Complex.I) = 1 := by
    linear_combination hs - (b : ℂ) ^ 2 * Complex.I_mul_I
  have h2 : 2 * ((b : ℂ) * b) - 1 - 2 * Complex.I * (0 - (b : ℂ) * r) =
      -(r - (b : ℂ) * Complex.I) ^ 2 := by
    linear_combination hs + (b : ℂ) ^ 2 * Complex.I_mul_I
  rw [e, h2, neg_mul_neg, ← mul_pow, h1, one_pow]

theorem phase_eq_on_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {θ : ℝ} (hθ : θ = 2 * arccos a) :
    (1 : ℂ) = (2 * ((a : ℂ) * a) - 1 - 2 * Complex.I * ((a : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ))) *
      Complex.exp (Complex.I * (θ : ℂ)) := by
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
    push_cast
    ring
  have he := exp_arccos_mul_I (t := a) (by linarith) ha1
  set r := (Real.sqrt (1 - a ^ 2) : ℂ)
  have e : Complex.exp (Complex.I * (θ : ℂ)) = ((a : ℂ) + r * Complex.I) ^ 2 := by
    rw [hθ]
    push_cast
    rw [show Complex.I * (2 * (arccos a : ℂ)) =
      Complex.I * (arccos a : ℂ) + Complex.I * (arccos a : ℂ) by ring, Complex.exp_add, he]
    exact (sq _).symm
  have h1 : ((a : ℂ) - r * Complex.I) * ((a : ℂ) + r * Complex.I) = 1 := by
    linear_combination hs - r ^ 2 * Complex.I_mul_I
  have h2 : 2 * ((a : ℂ) * a) - 1 - 2 * Complex.I * ((a : ℂ) * r) =
      ((a : ℂ) - r * Complex.I) ^ 2 := by
    linear_combination hs - r ^ 2 * Complex.I_mul_I
  rw [e, h2, ← mul_pow, h1, one_pow]

theorem productPhase_eq_contourMap_mul {w : ℂ} (hw : w ∈ quarterContour) {θ : ℝ}
    (h₁ : w.im = 0 → θ = 2 * arccos w.re) (h₂ : w.re = 0 → θ = π + 2 * arcsin w.im)
    (h₃ : w.re ^ 2 + w.im ^ 2 = 1 → θ = 2 * π * (1 - w.re)) :
    productPhase w * ((w.im : ℂ) * (w.im : ℂ)) + 1 =
      contourMap w * Complex.exp (Complex.I * (θ : ℂ)) := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab⟩ := hw
  rw [productPhase_of_mem w ha0 ha1]
  unfold contourMap
  set a := w.re
  set b := w.im
  rcases mul_eq_zero.mp hab with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have e := phase_eq_on_imaginary hb0 hb1 (h₂ h)
      rw [h, phaseQuotient_zero, zero_mul, zero_add]
      refine e.trans (congrArg (· * _) ?_)
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
    · have e := phase_eq_on_real ha0 ha1 (h₁ h)
      rw [h]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      refine e.trans (congrArg (· * _) ?_)
      rfl
  · have h' : a ^ 2 + b ^ 2 = 1 := sub_eq_zero.mp h
    have e1 : Real.sqrt (1 - a ^ 2) = b := by
      rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb0]
    have e2 : Real.sqrt (1 - b ^ 2) = a := by
      rw [show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha0]
    have h'' : (a : ℂ) * a + (b : ℂ) * b = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        show a * a + b * b = 1 by nlinarith, Complex.ofReal_one]
    have hg : 2 * ((a : ℂ) * a) + 2 * ((b : ℂ) * b) - 1 - 2 * Complex.I *
        ((a : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) - (b : ℂ) * (Real.sqrt (1 - b ^ 2) : ℂ)) = 1 := by
      rw [e1, e2]
      linear_combination (2 : ℂ) * h''
    have e : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (-(2 * π * Complex.I * a)) := by
      rw [h₃ h']
      push_cast
      rw [show Complex.I * (2 * (π : ℂ) * (1 - a)) =
          2 * π * Complex.I + -(2 * π * Complex.I * a) by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, one_mul]
    have hq := phaseQuotient_mul a (by linarith)
    have hb2 : (b : ℂ) * b = 1 - (a : ℂ) ^ 2 := by
      rw [pow_two]
      linear_combination h''
    rw [hg, one_mul, e, hb2, hq]
    ring

end Bost.Asymptotic

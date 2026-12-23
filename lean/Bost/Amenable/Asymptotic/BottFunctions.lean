module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ComplexConjugate

namespace Bost.Asymptotic


def cubeAlpha (r : ℝ) : ℝ := r * (1 - r)

theorem cubeAlpha_nonneg (r : I) : 0 ≤ cubeAlpha r :=
  mul_nonneg r.property.1 (sub_nonneg.mpr r.property.2)

def stereoDenominator (r x : ℝ) : ℝ :=
  cubeAlpha r ^ 2 * cubeAlpha x ^ 2 + (2 * r - 1) ^ 2 * cubeAlpha x ^ 2 +
    (2 * x - 1) ^ 2 * cubeAlpha r ^ 2

def stereoDiagonal (r x : ℝ) : ℝ :=
  cubeAlpha r ^ 2 * cubeAlpha x ^ 2 / stereoDenominator r x

def stereoCorner (r x : ℝ) : ℂ :=
  ((cubeAlpha r * cubeAlpha x / stereoDenominator r x : ℝ) : ℂ) *
    (((2 * r - 1) * cubeAlpha x : ℝ) + ((2 * x - 1) * cubeAlpha r : ℝ) * Complex.I)

def circlePoint (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) - 1

def rotationDiagonal (r x : ℝ) : ℝ := cubeAlpha r * Complex.normSq (circlePoint x)

def rotationCorner (r x : ℝ) : ℂ :=
  (Real.sqrt (cubeAlpha r) : ℂ) *
    (-(r : ℂ) * circlePoint x + (1 - (r : ℂ)) * conj (circlePoint x))

theorem circlePoint_zero : circlePoint 0 = 0 := by
  rw [circlePoint, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

theorem circlePoint_one : circlePoint 1 = 0 := by
  rw [circlePoint, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, sub_self]

theorem circlePoint_unitary (x : ℝ) :
    conj (circlePoint x) + circlePoint x + conj (circlePoint x) * circlePoint x = 0 := by
  have h : conj (Complex.exp (2 * Real.pi * Complex.I * x)) *
      Complex.exp (2 * Real.pi * Complex.I * x) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    refine (congrArg Complex.exp ?_).trans Complex.exp_zero
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [circlePoint, map_sub, map_one]
  linear_combination h

theorem circlePoint_re (x : ℝ) : (circlePoint x).re = Real.cos (2 * Real.pi * x) - 1 := by
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circlePoint, h, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]

theorem circlePoint_im (x : ℝ) : (circlePoint x).im = Real.sin (2 * Real.pi * x) := by
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circlePoint, h, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]

theorem continuous_cubeAlpha : Continuous cubeAlpha := by
  unfold cubeAlpha
  fun_prop

theorem continuous_stereoDenominator :
    Continuous fun z : ℝ × ℝ => stereoDenominator z.1 z.2 := by
  unfold stereoDenominator cubeAlpha
  fun_prop

theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

theorem stereoDenominator_eq_zero {r x : ℝ} (h : stereoDenominator r x = 0) :
    cubeAlpha r = 0 ∧ cubeAlpha x = 0 := by
  unfold stereoDenominator at h
  have h1 := mul_nonneg (sq_nonneg (cubeAlpha r)) (sq_nonneg (cubeAlpha x))
  have h2 := mul_nonneg (sq_nonneg (2 * r - 1)) (sq_nonneg (cubeAlpha x))
  have h3 := mul_nonneg (sq_nonneg (2 * x - 1)) (sq_nonneg (cubeAlpha r))
  have hr (t : ℝ) (ht : cubeAlpha t = 0) : (2 * t - 1) ^ 2 = 1 := by
    unfold cubeAlpha at ht
    nlinarith
  have h4 : cubeAlpha r ^ 2 * cubeAlpha x ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have h6 := pow_eq_zero_iff two_ne_zero |>.mp h5
    refine ⟨h6, pow_eq_zero_iff two_ne_zero |>.mp ?_⟩
    have h7 : (2 * r - 1) ^ 2 * cubeAlpha x ^ 2 = 0 := by linarith
    rwa [hr r h6, one_mul] at h7
  · have h6 := pow_eq_zero_iff two_ne_zero |>.mp h5
    refine ⟨pow_eq_zero_iff two_ne_zero |>.mp ?_, h6⟩
    have h7 : (2 * x - 1) ^ 2 * cubeAlpha r ^ 2 = 0 := by linarith
    rwa [hr x h6, one_mul] at h7

theorem stereoDenominator_nonneg (r x : ℝ) : 0 ≤ stereoDenominator r x := by
  unfold stereoDenominator
  positivity

theorem stereoDiagonal_le {r x : ℝ} (hr : 2 * r - 1 ≠ 0) :
    stereoDiagonal r x ≤ cubeAlpha r ^ 2 / (2 * r - 1) ^ 2 := by
  have hr2 : 0 < (2 * r - 1) ^ 2 := by positivity
  unfold stereoDiagonal
  by_cases h : stereoDenominator r x = 0
  · rw [h, div_zero]
    positivity
  have hD : 0 < stereoDenominator r x := lt_of_le_of_ne (stereoDenominator_nonneg r x) (Ne.symm h)
  rw [div_le_div_iff₀ hD hr2]
  unfold stereoDenominator
  nlinarith [mul_nonneg (sq_nonneg (cubeAlpha r)) (mul_nonneg (sq_nonneg (cubeAlpha r))
    (sq_nonneg (cubeAlpha x))), mul_nonneg (sq_nonneg (cubeAlpha r))
    (mul_nonneg (sq_nonneg (2 * x - 1)) (sq_nonneg (cubeAlpha r)))]

theorem stereo_projection (r x : ℝ) :
    stereoDiagonal r x ^ 2 + Complex.normSq (stereoCorner r x) = stereoDiagonal r x := by
  by_cases h : stereoDenominator r x = 0
  · have h1 : stereoDiagonal r x = 0 := by rw [stereoDiagonal, h, div_zero]
    have h2 : stereoCorner r x = 0 := by
      rw [stereoCorner, h, div_zero, Complex.ofReal_zero, zero_mul]
    rw [h1, h2, map_zero]
    ring
  rw [stereoCorner, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_add_mul_I,
    stereoDiagonal]
  field_simp
  unfold stereoDenominator
  ring

theorem norm_stereoCorner_le (r x : ℝ) : ‖stereoCorner r x‖ ^ 2 ≤ stereoDiagonal r x := by
  have h := stereo_projection r x
  rw [← Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (stereoDiagonal r x)]

theorem stereoDiagonal_nonneg (r x : ℝ) : 0 ≤ stereoDiagonal r x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (stereoDenominator_nonneg r x)

theorem stereoDiagonal_boundary {r x : ℝ} (h : cubeAlpha r = 0 ∨ cubeAlpha x = 0) :
    stereoDiagonal r x = 0 := by
  unfold stereoDiagonal
  rcases h with h | h <;> simp [h]

theorem continuous_stereoDiagonal : Continuous fun z : I × I => stereoDiagonal z.1 z.2 := by
  have hc : Continuous fun z : I × I => ((z.1 : ℝ), (z.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hD : Continuous fun z : I × I => stereoDenominator z.1 z.2 :=
    continuous_stereoDenominator.comp hc
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  by_cases h : stereoDenominator z₀.1 z₀.2 = 0
  · have h0 := (stereoDenominator_eq_zero h).1
    have hr : (2 * (z₀.1 : ℝ) - 1) ^ 2 = 1 := by
      unfold cubeAlpha at h0
      nlinarith
    have hr0 : (2 * (z₀.1 : ℝ) - 1) ≠ 0 := fun e => by
      rw [e] at hr
      norm_num at hr
    have hb : Tendsto (fun z : I × I => cubeAlpha z.1 ^ 2 / (2 * (z.1 : ℝ) - 1) ^ 2)
        (𝓝 z₀) (𝓝 0) := by
      have h1 : Tendsto (fun z : I × I => cubeAlpha z.1 ^ 2) (𝓝 z₀) (𝓝 (cubeAlpha z₀.1 ^ 2)) :=
        ((continuous_cubeAlpha.comp (continuous_subtype_val.comp continuous_fst)).pow 2).tendsto z₀
      have h2 : Tendsto (fun z : I × I => (2 * (z.1 : ℝ) - 1) ^ 2) (𝓝 z₀)
          (𝓝 ((2 * (z₀.1 : ℝ) - 1) ^ 2)) :=
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const).pow 2).tendsto z₀
      have h3 := h1.div h2 (pow_ne_zero 2 hr0)
      rw [h0, zero_pow two_ne_zero, zero_div] at h3
      exact h3
    have hne : ∀ᶠ z : I × I in 𝓝 z₀, 2 * (z.1 : ℝ) - 1 ≠ 0 :=
      (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const).continuousAt).eventually_ne hr0
    have hz : stereoDiagonal z₀.1 z₀.2 = 0 := stereoDiagonal_boundary (Or.inl h0)
    change Tendsto _ (𝓝 z₀) (𝓝 (stereoDiagonal z₀.1 z₀.2))
    rw [hz]
    refine squeeze_zero' (Eventually.of_forall fun z => stereoDiagonal_nonneg _ _) ?_ hb
    filter_upwards [hne] with z hz
    exact stereoDiagonal_le hz
  · unfold stereoDiagonal
    refine ContinuousAt.div ?_ hD.continuousAt h
    exact ((((continuous_cubeAlpha.comp (continuous_subtype_val.comp continuous_fst)).pow 2).mul
      ((continuous_cubeAlpha.comp (continuous_subtype_val.comp continuous_snd)).pow
        2))).continuousAt

theorem continuous_stereoCorner : Continuous fun z : I × I => stereoCorner z.1 z.2 := by
  have hc : Continuous fun z : I × I => ((z.1 : ℝ), (z.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hD : Continuous fun z : I × I => stereoDenominator z.1 z.2 :=
    continuous_stereoDenominator.comp hc
  have ha : Continuous fun z : I × I => cubeAlpha z.1 :=
    continuous_cubeAlpha.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous fun z : I × I => cubeAlpha z.2 :=
    continuous_cubeAlpha.comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  by_cases h : stereoDenominator z₀.1 z₀.2 = 0
  · have h0 : stereoCorner z₀.1 z₀.2 = 0 := by
      rw [stereoCorner, h, div_zero, Complex.ofReal_zero, zero_mul]
    have hd : stereoDiagonal z₀.1 z₀.2 = 0 := by rw [stereoDiagonal, h, div_zero]
    change Tendsto _ (𝓝 z₀) (𝓝 (stereoCorner z₀.1 z₀.2))
    rw [h0]
    have hs : Tendsto (fun z : I × I => Real.sqrt (stereoDiagonal z.1 z.2)) (𝓝 z₀) (𝓝 0) := by
      have h' := (continuous_stereoDiagonal.tendsto z₀).sqrt
      rwa [hd, Real.sqrt_zero] at h'
    refine squeeze_zero_norm (fun z => ?_) hs
    exact Real.le_sqrt_of_sq_le (norm_stereoCorner_le _ _)
  · unfold stereoCorner
    refine (Complex.continuous_ofReal.continuousAt.comp
      (((ha.mul hb).continuousAt).div hD.continuousAt h)).mul (Continuous.continuousAt ?_)
    exact (Complex.continuous_ofReal.comp (((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul hb)).add
      ((Complex.continuous_ofReal.comp (((continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)).sub continuous_const).mul ha)).mul
          continuous_const)

theorem rotation_projection (r x : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    rotationDiagonal r x ^ 2 + Complex.normSq (rotationCorner r x) = rotationDiagonal r x := by
  have hs : ((Real.sqrt (cubeAlpha r) : ℝ) : ℂ) ^ 2 = (r : ℂ) * (1 - r) := by
    rw [← Complex.ofReal_pow,
      Real.sq_sqrt (show 0 ≤ cubeAlpha r from mul_nonneg h0 (sub_nonneg.mpr h1)), cubeAlpha]
    push_cast
    ring
  have hu := circlePoint_unitary x
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj, rotationDiagonal,
    Complex.ofReal_mul, ← Complex.mul_conj, rotationCorner, cubeAlpha]
  rw [show Real.sqrt (r * (1 - r)) = Real.sqrt (cubeAlpha r) from rfl]
  simp only [map_mul, map_add, map_neg, map_sub, map_one, Complex.conj_ofReal, Complex.conj_conj,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  generalize circlePoint x = w at hu ⊢
  generalize conj w = z at hu ⊢
  generalize ((Real.sqrt (cubeAlpha r) : ℝ) : ℂ) = s at hs ⊢
  linear_combination ((-(r : ℂ) * w + (1 - r) * z) * (-(r : ℂ) * z + (1 - r) * w)) * hs +
    ((r : ℂ) * (1 - r)) ^ 2 * (w * z - w - z) * hu

def bottBlendDiagonal (s r x : ℝ) : ℝ :=
  (1 - s) * stereoDiagonal r x + s * rotationDiagonal r x

def bottBlendCorner (s r x : ℝ) : ℂ :=
  ((1 - s : ℝ) : ℂ) * stereoCorner r x + (s : ℂ) * rotationCorner r x

def bottRadius (s r x : ℝ) : ℝ :=
  Real.sqrt ((2 * bottBlendDiagonal s r x - 1) ^ 2 +
    4 * Complex.normSq (bottBlendCorner s r x))

theorem rotationDiagonal_boundary {r x : ℝ} (h : (r = 0 ∨ r = 1) ∨ (x = 0 ∨ x = 1)) :
    rotationDiagonal r x = 0 ∧ rotationCorner r x = 0 := by
  unfold rotationDiagonal rotationCorner cubeAlpha
  rcases h with (rfl | rfl) | (rfl | rfl) <;> simp [circlePoint_zero, circlePoint_one]

theorem stereo_boundary {r x : ℝ} (h : (r = 0 ∨ r = 1) ∨ (x = 0 ∨ x = 1)) :
    stereoDiagonal r x = 0 ∧ stereoCorner r x = 0 := by
  have h' : cubeAlpha r = 0 ∨ cubeAlpha x = 0 := by
    unfold cubeAlpha
    rcases h with (rfl | rfl) | (rfl | rfl) <;> norm_num
  refine ⟨stereoDiagonal_boundary h', ?_⟩
  unfold stereoCorner
  rcases h' with h' | h' <;> simp [h']

theorem bottRadius_pos {s r x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < bottRadius s r x := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) fun h => ?_)
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))).mp h.symm
  have hK : 2 * bottBlendDiagonal s r x - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
  have hM : bottBlendCorner s r x = 0 :=
    Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  by_cases hb : (r = 0 ∨ r = 1) ∨ (x = 0 ∨ x = 1)
  · rw [bottBlendDiagonal, (stereo_boundary hb).1, (rotationDiagonal_boundary hb).1] at hK
    norm_num at hK
  simp only [not_or] at hb
  obtain ⟨⟨hr0', hr1'⟩, hx0', hx1'⟩ := hb
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
  have hrq : r < 1 := lt_of_le_of_ne hr1 hr1'
  have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
  have hxq : x < 1 := lt_of_le_of_ne hx1 hx1'
  have ha : 0 < cubeAlpha r := mul_pos hrp (sub_pos.mpr hrq)
  have hb : 0 < cubeAlpha x := mul_pos hxp (sub_pos.mpr hxq)
  have hD : 0 < stereoDenominator r x :=
    lt_of_le_of_ne (stereoDenominator_nonneg r x) fun e =>
      ha.ne' (stereoDenominator_eq_zero e.symm).1
  have hc : 0 < 1 - Real.cos (2 * Real.pi * x) := by
    have h : Real.cos (2 * Real.pi * x) ≠ 1 := fun e => by
      have h := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * Real.pi * x)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).mp e
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos hxp]
    exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) h)
  have hroot : 0 < Real.sqrt (cubeAlpha r) := Real.sqrt_pos.mpr ha
  have hfac : 0 < cubeAlpha r * cubeAlpha x / stereoDenominator r x :=
    div_pos (mul_pos ha hb) hD
  have hre : (bottBlendCorner s r x).re = (2 * r - 1) *
      ((1 - s) * (cubeAlpha r * cubeAlpha x / stereoDenominator r x * cubeAlpha x) +
        s * (Real.sqrt (cubeAlpha r) * (1 - Real.cos (2 * Real.pi * x)))) := by
    simp only [bottBlendCorner, stereoCorner, rotationCorner, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, circlePoint_re,
      circlePoint_im]
    ring
  have him : (bottBlendCorner s r x).im =
      (1 - s) * ((2 * x - 1) * (cubeAlpha r * cubeAlpha x / stereoDenominator r x *
        cubeAlpha r)) + s * (Real.sqrt (cubeAlpha r) * -Real.sin (2 * Real.pi * x)) := by
    simp only [bottBlendCorner, stereoCorner, rotationCorner, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, circlePoint_re,
      circlePoint_im]
    ring
  have hcomb {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < (1 - s) * p + s * q := by
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) hp.le) (mul_pos h hq)
  have hr2 : r = 1 / 2 := by
    have h := hre
    rw [hM, Complex.zero_re] at h
    have h' := (mul_eq_zero.mp h.symm).resolve_right
      (hcomb (mul_pos hfac hb) (mul_pos hroot hc)).ne'
    linarith
  have hx2 : x = 1 / 2 := by
    have h := him
    rw [hM, Complex.zero_im] at h
    rcases lt_trichotomy x (1 / 2) with hx | hx | hx
    · have hsin : 0 < Real.sin (2 * Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have h3 := hcomb (mul_pos (show 0 < 1 - 2 * x by linarith) (mul_pos hfac ha))
        (mul_pos hroot hsin)
      linarith
    · exact hx
    · have hsin : Real.sin (2 * Real.pi * x) < 0 := by
        have e : Real.sin (2 * Real.pi * x) = -Real.sin (2 * Real.pi * x - Real.pi) := by
          rw [Real.sin_sub_pi, neg_neg]
        rw [e, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      have h3 := hcomb (mul_pos (show 0 < 2 * x - 1 by linarith) (mul_pos hfac ha))
        (mul_pos hroot (neg_pos.mpr hsin))
      linarith
  have h1' : stereoDiagonal r x = 1 := by
    have e : stereoDenominator r x = cubeAlpha r ^ 2 * cubeAlpha x ^ 2 := by
      rw [stereoDenominator, hr2, hx2]
      ring
    rw [stereoDiagonal, ← e, div_self hD.ne']
  have h2' : rotationDiagonal r x = 1 := by
    have e : circlePoint x = -2 := by
      have h : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [circlePoint, hx2, h, Complex.exp_pi_mul_I]
      norm_num
    rw [rotationDiagonal, e, hr2, cubeAlpha, Complex.normSq_neg]
    norm_num [Complex.normSq_ofNat]
  rw [bottBlendDiagonal, h1', h2'] at hK
  linarith

end Bost.Asymptotic

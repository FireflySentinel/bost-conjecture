module

public import Bost.KK.Bott11.Plane.Reflection
public import Bost.Amenable.HermiteLadder
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
open MeasureTheory Polynomial Bost.Amenable

namespace Bost.KK.Bott11.Osc

abbrev Sp := hermSpan 2

theorem herm_comp_neg (n : ℕ) : (herm n).comp (-X) = C ((-1) ^ n) * herm n := by
  induction n with
  | zero => simp [herm_zero]
  | succ n ih =>
    have hd : (derivative (herm n)).comp (-X) = -(C ((-1) ^ n) * derivative (herm n)) := by
      have h := congrArg derivative ih
      rw [derivative_comp, derivative_neg, derivative_X, derivative_C_mul] at h
      rw [← h]
      ring
    rw [herm_succ, sub_comp, mul_comp, mul_comp, X_comp, ofNat_comp, hd, ih, pow_succ, map_mul,
      map_neg, map_one]
    ring

theorem hermFun_neg (n : ℕ) (t : ℝ) : hermFun n (-t) = (-1) ^ n * hermFun n t := by
  have h := congrArg (fun p : ℝ[X] => p.eval t) (herm_comp_neg n)
  simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] at h
  rw [hermFun, hermFun, h, neg_sq]
  ring

theorem hermD_two (α : Fin 2 → ℕ) (x : Plane.Euc) :
    hermD α x = hermFun (α 0) (x 0) * hermFun (α 1) (x 1) := Fin.prod_univ_two _

theorem hermD_mirror (α : Fin 2 → ℕ) (x : Plane.Euc) :
    hermD α (Plane.mirror x) = (-1) ^ (α 1) * hermD α x := by
  rw [hermD_two, hermD_two, Plane.mirror_zero, Plane.mirror_one, hermFun_neg]
  ring

def mirF (p : Plane.Euc → ℝ) (x : Plane.Euc) : ℝ := p (Plane.mirror x)

def axis (j : Fin 2) : Plane.Euc := EuclideanSpace.single j 1

def dF (j : Fin 2) (p : Plane.Euc → ℝ) (x : Plane.Euc) : ℝ := lineDeriv ℝ p x (axis j)

theorem hermD_mem (α : Fin 2 → ℕ) : hermD α ∈ Sp := Submodule.subset_span ⟨α, rfl⟩

theorem mirF_mem {p : Plane.Euc → ℝ} (hp : p ∈ Sp) : mirF p ∈ Sp := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, rfl⟩ := hp
    have h : mirF (hermD α) = (-1 : ℝ) ^ (α 1) • hermD α := funext fun x => hermD_mirror α x
    rw [h]
    exact Sp.smul_mem _ (hermD_mem α)
  | zero => exact Sp.zero_mem
  | add p q _ _ hp hq => exact Sp.add_mem hp hq
  | smul c p _ hp => exact Sp.smul_mem c hp

theorem lineDeriv_mem {p : Plane.Euc → ℝ} (hp : p ∈ Sp) (j : Fin 2) :
    dF j p ∈ Sp ∧ ∀ x, HasLineDerivAt ℝ p (dF j p x) x (axis j) := by
  have key : ∃ p' ∈ Sp, ∀ x, HasLineDerivAt ℝ p (p' x) x (axis j) := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨α, rfl⟩ := hp
      refine ⟨Real.sqrt ((α j : ℝ) / 2) • hermD (dn j α) -
        Real.sqrt (((α j : ℝ) + 1) / 2) • hermD (up j α), ?_, fun x => ?_⟩
      · exact Sp.sub_mem (Sp.smul_mem _ (hermD_mem _)) (Sp.smul_mem _ (hermD_mem _))
      · exact hasLineDerivAt_hermD α j x
    | zero =>
      exact ⟨0, Sp.zero_mem, fun x => hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
    | add p q _ _ hp hq =>
      obtain ⟨p', hp', dp⟩ := hp
      obtain ⟨q', hq', dq⟩ := hq
      exact ⟨p' + q', Sp.add_mem hp' hq', fun x => HasDerivAt.add (dp x) (dq x)⟩
    | smul c p _ hp =>
      obtain ⟨p', hp', dp⟩ := hp
      exact ⟨c • p', Sp.smul_mem c hp', fun x => HasDerivAt.const_smul c (dp x)⟩
  obtain ⟨p', hp', d⟩ := key
  have e : dF j p = p' := funext fun x => (d x).lineDeriv
  rw [e]
  exact ⟨hp', d⟩

theorem memLp_of_mem {p : Plane.Euc → ℝ} (hp : p ∈ Sp) : MemLp p 2 volume := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, rfl⟩ := hp
    refine (memLp_hermD α).congr_norm (continuous_hermD α).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by rw [Complex.norm_real]
  | zero => exact MemLp.zero
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

def weight (x : Plane.Euc) : ℝ := Real.sqrt ((1 + x 0 ^ 2 + x 1 ^ 2)⁻¹)

theorem weight_nonneg (x : Plane.Euc) : 0 ≤ weight x := Real.sqrt_nonneg _

theorem den_pos (x : Plane.Euc) : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity

theorem weight_sq (x : Plane.Euc) : weight x ^ 2 = (1 + x 0 ^ 2 + x 1 ^ 2)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (den_pos x).le)

theorem weight_pos (x : Plane.Euc) : 0 < weight x := Real.sqrt_pos.mpr (inv_pos.mpr (den_pos x))

theorem weight_le_one (x : Plane.Euc) : weight x ≤ 1 := by
  refine Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ ?_)
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem coord_sq_weight_le (j : Fin 2) (x : Plane.Euc) : (x j * weight x) ^ 2 ≤ 1 := by
  rw [mul_pow, weight_sq, ← div_eq_mul_inv, div_le_one (den_pos x)]
  fin_cases j <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem abs_coord_weight_le (j : Fin 2) (x : Plane.Euc) : |x j * weight x| ≤ 1 :=
  abs_le_of_sq_le_sq (by rw [one_pow]; exact coord_sq_weight_le j x) zero_le_one

def slope (j k : Fin 2) (x : Plane.Euc) : ℝ :=
  (if j = k then weight x else 0) - x j * x k * weight x ^ 3

theorem abs_slope_le (j k : Fin 2) (x : Plane.Euc) : |slope j k x| ≤ 1 := by
  have hw0 := weight_nonneg x
  have hw1 := weight_le_one x
  unfold slope
  split_ifs with h
  · subst h
    have e : weight x - x j * x j * weight x ^ 3 = weight x * (1 - (x j * weight x) ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg hw0]
    have h1 := coord_sq_weight_le j x
    have h0 := sq_nonneg (x j * weight x)
    have h2 : |1 - (x j * weight x) ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul hw1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have e : 0 - x j * x k * weight x ^ 3 =
        -((x j * weight x) * (x k * weight x) * weight x) := by ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_nonneg hw0]
    have h2 : |x j * weight x| * |x k * weight x| ≤ 1 :=
      (mul_le_mul (abs_coord_weight_le j x) (abs_coord_weight_le k x) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h2 hw1 hw0 zero_le_one).trans_eq (one_mul 1)

theorem continuous_weight : Continuous weight :=
  Real.continuous_sqrt.comp ((by fun_prop : Continuous fun x : Plane.Euc =>
    1 + x 0 ^ 2 + x 1 ^ 2).inv₀ fun x => (den_pos x).ne')

theorem continuous_slope (j k : Fin 2) : Continuous (slope j k) := by
  unfold slope
  have h1 := continuous_weight
  split_ifs <;> fun_prop

theorem shift_coord (x : Plane.Euc) (j i : Fin 2) (t : ℝ) :
    (x + t • axis j) i = x i + if i = j then t else 0 := by
  rw [axis, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

theorem hasDerivAt_weight (k : Fin 2) (x : Plane.Euc) :
    HasDerivAt (fun t : ℝ => weight (x + t • axis k)) (-(x k * weight x ^ 3)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + (x + t • axis k) 0 ^ 2 + (x + t • axis k) 1 ^ 2)
      (2 * x k) 0 := by
    simp only [shift_coord]
    have hc (c : ℝ) : HasDerivAt (fun t : ℝ => c + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add c
    fin_cases k
    · have h := (((hc (x 0)).pow 2).const_add 1).add_const (x 1 ^ 2)
      simpa using h
    · have h := (((hc (x 1)).pow 2).const_add (1 + x 0 ^ 2))
      simpa using h
  have h0 : x + (0 : ℝ) • axis k = x := by rw [zero_smul, add_zero]
  have hd := den_pos x
  have h2 := h1.fun_inv (by rw [h0]; exact hd.ne')
  have h3 := h2.sqrt (by rw [h0]; exact inv_ne_zero hd.ne')
  rw [h0] at h3
  refine h3.congr_deriv ?_
  change -(2 * x k) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 / (2 * weight x) = -(x k * weight x ^ 3)
  have hw := weight_pos x
  have e : (1 + x 0 ^ 2 + x 1 ^ 2) = (weight x ^ 2)⁻¹ := by rw [weight_sq, inv_inv]
  rw [e]
  field_simp

theorem hasLineDerivAt_coord_weight (j k : Fin 2) (x : Plane.Euc) :
    HasLineDerivAt ℝ (fun x : Plane.Euc => x j * weight x) (slope j k x) x (axis k) := by
  have hc : HasDerivAt (fun t : ℝ => (x + t • axis k) j) (if j = k then 1 else 0) 0 := by
    simp only [shift_coord]
    split_ifs
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
    · simpa using hasDerivAt_const (0 : ℝ) (x j)
  have h := hc.fun_mul (hasDerivAt_weight k x)
  have h0 : x + (0 : ℝ) • axis k = x := by rw [zero_smul, add_zero]
  rw [h0] at h
  refine h.congr_deriv ?_
  unfold slope
  split_ifs <;> ring

theorem integrable_weighted {m u v : Plane.Euc → ℝ} (hm : Continuous m) (bm : ∀ x, |m x| ≤ 1)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => m x * (u x * v x)) := by
  refine (hu.integrable_mul hv).bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact bm x

theorem parts (j k : Fin 2) {u v : Plane.Euc → ℝ} (hu : u ∈ Sp) (hv : v ∈ Sp) :
    ∫ x, (x j * weight x) * (dF k u x * v x + u x * dF k v x) =
      -∫ x, slope j k x * (u x * v x) := by
  have du := (lineDeriv_mem hu k)
  have dv := (lineDeriv_mem hv k)
  have hm : Continuous fun x : Plane.Euc => x j * weight x :=
    (continuous_coord j).mul continuous_weight
  have bm := abs_coord_weight_le j
  have i1 : Integrable (fun x => (x j * weight x) * (dF k u x * v x + u x * dF k v x)) := by
    simp only [mul_add]
    exact (integrable_weighted hm bm (memLp_of_mem du.1) (memLp_of_mem hv)).add
      (integrable_weighted hm bm (memLp_of_mem hu) (memLp_of_mem dv.1))
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := axis k) (f := fun x => x j * weight x)
    (f' := slope j k) (g := fun x => u x * v x) (g' := fun x => dF k u x * v x + u x * dF k v x)
    ?_ i1 ?_ (fun x _ => hasLineDerivAt_coord_weight j k x)
    (fun x _ => HasDerivAt.fun_mul (du.2 x) (dv.2 x) |>.congr_deriv (by rw [zero_smul, add_zero]))
  · exact integrable_weighted (continuous_slope j k) (abs_slope_le j k) (memLp_of_mem hu)
      (memLp_of_mem hv)
  · exact integrable_weighted hm bm (memLp_of_mem hu) (memLp_of_mem hv)

theorem integral_mirror (f : Plane.Euc → ℝ) : ∫ x, f (Plane.mirror x) = ∫ x, f x :=
  Plane.mirror_measurePreserving.integral_comp
    Plane.mirror.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f

theorem mirror_axis_zero (x : Plane.Euc) (t : ℝ) :
    Plane.mirror (x + t • axis 0) = Plane.mirror x + t • axis 0 := by
  have h : Plane.mirror (axis 0) = axis 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change Plane.mirror (axis 0) 0 = axis 0 0
      rw [Plane.mirror_zero]
    · change Plane.mirror (axis 0) 1 = axis 0 1
      rw [Plane.mirror_one]
      simp [axis]
  rw [map_add, map_smul, h]

theorem mirror_axis_one (x : Plane.Euc) (t : ℝ) :
    Plane.mirror (x + t • axis 1) = Plane.mirror x + (-t) • axis 1 := by
  have h : Plane.mirror (axis 1) = -axis 1 := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change Plane.mirror (axis 1) 0 = (-axis 1 : Plane.Euc) 0
      rw [Plane.mirror_zero]
      simp [axis]
    · change Plane.mirror (axis 1) 1 = (-axis 1 : Plane.Euc) 1
      rw [Plane.mirror_one]
      rfl
  rw [map_add, map_smul, h, smul_neg, neg_smul]

theorem dF_mirF_zero {p : Plane.Euc → ℝ} (hp : p ∈ Sp) (x : Plane.Euc) :
    dF 0 (mirF p) x = dF 0 p (Plane.mirror x) := by
  refine HasLineDerivAt.lineDeriv ?_
  unfold HasLineDerivAt mirF
  simp only [mirror_axis_zero]
  exact (lineDeriv_mem hp 0).2 (Plane.mirror x)

theorem dF_mirF_one {p : Plane.Euc → ℝ} (hp : p ∈ Sp) (x : Plane.Euc) :
    dF 1 (mirF p) x = -dF 1 p (Plane.mirror x) := by
  refine HasLineDerivAt.lineDeriv ?_
  unfold HasLineDerivAt mirF
  simp only [mirror_axis_one]
  have h : HasDerivAt (fun t : ℝ => p (Plane.mirror x + t • axis 1))
      (dF 1 p (Plane.mirror x)) (-0) := by
    rw [neg_zero]
    exact (lineDeriv_mem hp 1).2 (Plane.mirror x)
  have h' := h.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [mul_neg, mul_one] at h'
  exact h'

theorem weight_mirror (x : Plane.Euc) : weight (Plane.mirror x) = weight x := by
  rw [weight, weight, Plane.mirror_zero, Plane.mirror_one, neg_sq]

theorem abs_integral_slope_le {m u v s t : Plane.Euc → ℝ} (bm : ∀ x, |m x| ≤ 1) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hs : MemLp s 2 volume)
    (ht : MemLp t 2 volume) (ε : ℝ) (hε : |ε| = 1) :
    |∫ x, m x * (u x * v x + ε * (s x * t x))| ≤
      ((∫ x, u x ^ 2) + (∫ x, v x ^ 2) + (∫ x, s x ^ 2) + (∫ x, t x ^ 2)) / 2 := by
  have hi : Integrable (fun x => (u x ^ 2 + v x ^ 2 + s x ^ 2 + t x ^ 2) / 2) :=
    (((hu.integrable_sq.add hv.integrable_sq).add hs.integrable_sq).add
      ht.integrable_sq).div_const 2
  have e : ∫ x, (u x ^ 2 + v x ^ 2 + s x ^ 2 + t x ^ 2) / 2 =
      ((∫ x, u x ^ 2) + (∫ x, v x ^ 2) + (∫ x, s x ^ 2) + (∫ x, t x ^ 2)) / 2 := by
    rw [integral_div, integral_add ?_ ht.integrable_sq, integral_add ?_ hs.integrable_sq,
      integral_add hu.integrable_sq hv.integrable_sq]
    · exact hu.integrable_sq.add hv.integrable_sq
    · exact (hu.integrable_sq.add hv.integrable_sq).add hs.integrable_sq
  rw [← e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x)]
  have h2 : |ε * (s x * t x)| ≤ (s x ^ 2 + t x ^ 2) / 2 := by
    rw [abs_mul, hε, one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (s x + t x), sq_nonneg (s x - t x)]
  refine (mul_le_mul (bm x) (abs_add_le _ _) (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  linarith

def cross (p q r s : Plane.Euc → ℝ) (x : Plane.Euc) : ℝ :=
  (-dF 0 q x - mirF (dF 1 q) x) * (x 0 * r x + x 1 * mirF r x) +
  (dF 0 p x - mirF (dF 1 p) x) * (x 0 * s x + x 1 * mirF s x) +
  (dF 0 s x + mirF (dF 1 s) x) * (x 0 * p x - x 1 * mirF p x) +
  (-dF 0 r x + mirF (dF 1 r) x) * (x 0 * q x - x 1 * mirF q x)

theorem cross_lower {p q r s : Plane.Euc → ℝ} (hp : p ∈ Sp) (hq : q ∈ Sp) (hr : r ∈ Sp)
    (hs : s ∈ Sp) :
    Integrable (fun x => weight x * cross p q r s x) ∧
      -2 * ((∫ x, p x ^ 2) + (∫ x, q x ^ 2) + (∫ x, r x ^ 2) + (∫ x, s x ^ 2)) ≤
        ∫ x, weight x * cross p q r s x := by
  have mp := mirF_mem hp
  have mq := mirF_mem hq
  have mr := mirF_mem hr
  have ms := mirF_mem hs
  have L {f : Plane.Euc → ℝ} (hf : f ∈ Sp) : MemLp f 2 volume := memLp_of_mem hf
  have D (k : Fin 2) {f : Plane.Euc → ℝ} (hf : f ∈ Sp) : MemLp (dF k f) 2 volume :=
    L (lineDeriv_mem hf k).1
  have I (j : Fin 2) {f g : Plane.Euc → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
      Integrable (fun x => (x j * weight x) * (f x * g x)) :=
    integrable_weighted ((continuous_coord j).mul continuous_weight) (abs_coord_weight_le j) hf hg
  have M {f : Plane.Euc → ℝ} (hf : f ∈ Sp) (k : Fin 2) : MemLp (mirF (dF k f)) 2 volume :=
    L (mirF_mem (lineDeriv_mem hf k).1)
  let A (x : Plane.Euc) : ℝ := (x 0 * weight x) * (dF 0 p x * s x + p x * dF 0 s x) -
    (x 0 * weight x) * (dF 0 q x * r x + q x * dF 0 r x)
  let B (x : Plane.Euc) : ℝ :=
    (x 1 * weight x) * (dF 0 p x * mirF s x + p x * dF 0 (mirF s) x) -
    (x 1 * weight x) * (dF 0 q x * mirF r x + q x * dF 0 (mirF r) x)
  let C (x : Plane.Euc) : ℝ :=
    (x 0 * weight x) * (dF 1 (mirF q) x * r x + mirF q x * dF 1 r x) +
    (x 0 * weight x) * (dF 1 (mirF p) x * s x + mirF p x * dF 1 s x)
  let E (x : Plane.Euc) : ℝ := (x 1 * weight x) * (dF 1 q x * r x + q x * dF 1 r x) +
    (x 1 * weight x) * (dF 1 p x * s x + p x * dF 1 s x)
  let g (x : Plane.Euc) : ℝ := -((x 1 * weight x) * (dF 0 s x * mirF p x)) +
    (x 1 * weight x) * (dF 0 r x * mirF q x) +
    (x 0 * weight x) * (mirF (dF 1 s) x * p x) +
    (x 0 * weight x) * (mirF (dF 1 r) x * q x)
  have hA : Integrable A := by
    refine Integrable.sub ?_ ?_
    all_goals
      simp only [mul_add]
      exact (I 0 (D 0 (by assumption)) (L (by assumption))).add
        (I 0 (L (by assumption)) (D 0 (by assumption)))
  have hB : Integrable B := by
    refine Integrable.sub ?_ ?_
    all_goals
      simp only [mul_add]
      exact (I 1 (D 0 (by assumption)) (L (by assumption))).add
        (I 1 (L (by assumption)) (D 0 (by assumption)))
  have hC : Integrable C := by
    refine Integrable.add ?_ ?_
    all_goals
      simp only [mul_add]
      exact (I 0 (D 1 (by assumption)) (L (by assumption))).add
        (I 0 (L (by assumption)) (D 1 (by assumption)))
  have hE : Integrable E := by
    refine Integrable.add ?_ ?_
    all_goals
      simp only [mul_add]
      exact (I 1 (D 1 (by assumption)) (L (by assumption))).add
        (I 1 (L (by assumption)) (D 1 (by assumption)))
  have hg : Integrable g :=
    (((I 1 (D 0 hs) (L mp)).neg.add (I 1 (D 0 hr) (L mq))).add (I 0 (M hs 1) (L hp))).add
      (I 0 (M hr 1) (L hq))
  have hm (f : Plane.Euc → ℝ) (hf : Integrable f) : Integrable (fun x => f (Plane.mirror x)) :=
    (Plane.mirror_measurePreserving.integrable_comp_emb
      Plane.mirror.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding).mpr hf
  have key : (fun x => weight x * cross p q r s x) =
      fun x => A x + B x + C x + E (Plane.mirror x) + (g x - g (Plane.mirror x)) := by
    funext x
    have h0 : Plane.mirror x 0 = x 0 := Plane.mirror_zero x
    have h1 : Plane.mirror x 1 = -x 1 := Plane.mirror_one x
    simp only [A, B, C, E, g, cross, dF_mirF_zero hs, dF_mirF_zero hr, dF_mirF_one hq,
      dF_mirF_one hp, mirF, Plane.mirror_mirror, weight_mirror, h0, h1]
    ring
  have hsum : Integrable (fun x => A x + B x + C x + E (Plane.mirror x)) :=
    ((hA.add hB).add hC).add (hm E hE)
  have hdiff : Integrable (fun x => g x - g (Plane.mirror x)) := hg.sub (hm g hg)
  have hint : Integrable (fun x => weight x * cross p q r s x) := by
    rw [key]
    exact hsum.add hdiff
  refine ⟨hint, ?_⟩
  have total : ∫ x, weight x * cross p q r s x =
      (∫ x, A x) + (∫ x, B x) + (∫ x, C x) + ∫ x, E x := by
    have hz : ∫ x, (g x - g (Plane.mirror x)) = 0 := by
      rw [integral_sub hg (hm g hg), integral_mirror, sub_self]
    have h4 : ∫ x, (A x + B x + C x + E (Plane.mirror x)) =
        (∫ x, A x) + (∫ x, B x) + (∫ x, C x) + ∫ x, E x := by
      rw [integral_add ?_ (hm E hE), integral_add ?_ hC, integral_add hA hB, integral_mirror]
      · exact hA.add hB
      · exact (hA.add hB).add hC
    rw [key, integral_add hsum hdiff, hz, add_zero, h4]
  have S (j k : Fin 2) {u v a b : Plane.Euc → ℝ} (hu : u ∈ Sp) (hv : v ∈ Sp) (ha : a ∈ Sp)
      (hb : b ∈ Sp) (ε : ℝ) (hε : |ε| = 1) :
      |∫ x, ((x j * weight x) * (dF k u x * v x + u x * dF k v x) +
          ε * ((x j * weight x) * (dF k a x * b x + a x * dF k b x)))| ≤
        ((∫ x, u x ^ 2) + (∫ x, v x ^ 2) + (∫ x, a x ^ 2) + (∫ x, b x ^ 2)) / 2 := by
    have J {f g : Plane.Euc → ℝ} (hf : f ∈ Sp) (hg : g ∈ Sp) : Integrable
        (fun x => (x j * weight x) * (dF k f x * g x + f x * dF k g x)) := by
      simp only [mul_add]
      exact (I j (D k hf) (L hg)).add (I j (L hf) (D k hg))
    have N {f g : Plane.Euc → ℝ} (hf : f ∈ Sp) (hg : g ∈ Sp) :
        Integrable (fun x => slope j k x * (f x * g x)) :=
      integrable_weighted (continuous_slope j k) (abs_slope_le j k) (L hf) (L hg)
    have e : ∫ x, ((x j * weight x) * (dF k u x * v x + u x * dF k v x) +
          ε * ((x j * weight x) * (dF k a x * b x + a x * dF k b x))) =
        -∫ x, slope j k x * (u x * v x + ε * (a x * b x)) := by
      rw [integral_add (J hu hv) ((J ha hb).const_mul ε), integral_const_mul,
        parts j k hu hv, parts j k ha hb]
      have h : (fun x => slope j k x * (u x * v x + ε * (a x * b x))) =
          fun x => slope j k x * (u x * v x) + ε * (slope j k x * (a x * b x)) :=
        funext fun x => by ring
      rw [h, integral_add (N hu hv) ((N ha hb).const_mul ε), integral_const_mul]
      ring
    rw [e, abs_neg]
    exact abs_integral_slope_le (abs_slope_le j k) (L hu) (L hv) (L ha)
      (L hb) ε hε
  have sq (f : Plane.Euc → ℝ) : ∫ x, mirF f x ^ 2 = ∫ x, f x ^ 2 :=
    integral_mirror fun x => f x ^ 2
  have nA := S 0 0 hp hs hq hr (-1) (by norm_num)
  have nB := S 1 0 hp ms hq mr (-1) (by norm_num)
  have nC := S 0 1 mq hr mp hs 1 abs_one
  have nE := S 1 1 hq hr hp hs 1 abs_one
  have eA : A = fun x => (x 0 * weight x) * (dF 0 p x * s x + p x * dF 0 s x) +
      (-1) * ((x 0 * weight x) * (dF 0 q x * r x + q x * dF 0 r x)) :=
    funext fun x => by
      simp only [A]
      ring
  have eB : B = fun x => (x 1 * weight x) * (dF 0 p x * mirF s x + p x * dF 0 (mirF s) x) +
      (-1) * ((x 1 * weight x) * (dF 0 q x * mirF r x + q x * dF 0 (mirF r) x)) :=
    funext fun x => by
      simp only [B]
      ring
  have eC : C = fun x => (x 0 * weight x) * (dF 1 (mirF q) x * r x + mirF q x * dF 1 r x) +
      1 * ((x 0 * weight x) * (dF 1 (mirF p) x * s x + mirF p x * dF 1 s x)) :=
    funext fun x => by
      simp only [C]
      ring
  have eE : E = fun x => (x 1 * weight x) * (dF 1 q x * r x + q x * dF 1 r x) +
      1 * ((x 1 * weight x) * (dF 1 p x * s x + p x * dF 1 s x)) :=
    funext fun x => by
      simp only [E]
      ring
  rw [← eA] at nA
  rw [← eB, sq, sq] at nB
  rw [← eC, sq, sq] at nC
  rw [← eE] at nE
  rw [total]
  linarith [(abs_le.mp nA).1, (abs_le.mp nB).1, (abs_le.mp nC).1, (abs_le.mp nE).1]

end Bost.KK.Bott11.Osc

import Bost.An.Pf.HS

/-!
# Direct sums of Hilbert–Schmidt forms

Sums of two spaces (`pairVec`, `pairForm`), finite sums of `L²` spaces (`layerVec`, `layerForm`), and
the space `ℝ^I` with the vectors `d_i e_i` (`rawVec`, `rawForm`) used for the banded matrices.
-/

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace Bost.An

/-! ## Two spaces -/

section Pair
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The vector `(x, y)` of `E ⊕ F`. -/
def pairVec (x : E) (y : F) : WithLp 2 (E × F) := WithLp.toLp 2 (x, y)

/-- The orthogonal sum of two forms. -/
def pairForm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) :
    WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F) →ₗ[ℝ] ℝ :=
  B.compl₁₂ (WithLp.fstₗ 2 ℝ E F) (WithLp.fstₗ 2 ℝ E F) +
    C.compl₁₂ (WithLp.sndₗ 2 ℝ E F) (WithLp.sndₗ 2 ℝ E F)

@[simp] theorem pairForm_pairVec (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (x x' : E)
    (y y' : F) : pairForm B C (pairVec x y) (pairVec x' y') = B x x' + C y y' := rfl

theorem norm_pairVec_sq (x : E) (y : F) : ‖pairVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp [pairVec]

theorem hsq_pairForm {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : F →ₗ[ℝ] F →ₗ[ℝ] ℝ} {q q' : ℝ} (hq : 0 ≤ q)
    (hq' : 0 ≤ q') (h : HSq B q) (h' : HSq C q') : HSq (pairForm B C) (q + q') :=
  HSq.of_orthogonal₂ (WithLp.fstₗ 2 ℝ E F) (WithLp.sndₗ 2 ℝ E F)
    (fun x y => WithLp.prod_inner_apply x y) (fun _ _ => rfl) hq hq' h h'

end Pair

/-! ## Finite sums of `L²` spaces -/

section Layers
variable {Λ : Type*} [Fintype Λ] {α : Λ → Type*} [∀ a, MeasurableSpace (α a)]
  {μ : ∀ a, Measure (α a)}

/-- The vector `(X_a)_a` of `⨁ L²(μ_a)`. -/
def layerVec (X : ∀ a, α a → ℝ) (hX : ∀ a, MemLp (X a) 2 (μ a)) :
    PiLp 2 fun a => Lp ℝ 2 (μ a) := WithLp.toLp 2 fun a => (hX a).toLp (X a)

theorem norm_layerVec_sq (X : ∀ a, α a → ℝ) (hX : ∀ a, MemLp (X a) 2 (μ a)) :
    ‖layerVec X hX‖ ^ 2 = ∑ a, ∫ z, X a z ^ 2 ∂μ a := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => norm_toLp_sq (hX a)

variable [∀ a, SFinite (μ a)]

/-- The form `∑_a ∫∫ K_a f_a ⊗ g_a`. -/
def layerForm (K : ∀ a, α a × α a → ℝ) (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) :
    (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] ℝ :=
  ∑ a, (kerForm (K a) (hK a)).compl₁₂ (PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)
    (PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)

theorem layerForm_apply' (K : ∀ a, α a × α a → ℝ) (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a)))
    (x y : PiLp 2 fun a => Lp ℝ 2 (μ a)) :
    layerForm K hK x y = ∑ a, kerForm (K a) (hK a) (x a) (y a) := by
  simp only [layerForm, LinearMap.sum_apply]
  rfl

theorem layerForm_layerVec (K : ∀ a, α a × α a → ℝ)
    (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) (X Y : ∀ a, α a → ℝ)
    (hX : ∀ a, MemLp (X a) 2 (μ a)) (hY : ∀ a, MemLp (Y a) 2 (μ a)) :
    layerForm K hK (layerVec X hX) (layerVec Y hY) =
      ∑ a, ∫ z, K a z * (X a z.1 * Y a z.2) ∂(μ a).prod (μ a) := by
  rw [layerForm_apply']
  exact Finset.sum_congr rfl fun a _ => kerForm_toLp (K a) (hK a) (hX a) (hY a)

theorem hsq_layerForm (K : ∀ a, α a × α a → ℝ)
    (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) :
    HSq (layerForm K hK) (∑ a, ∫ z, K a z ^ 2 ∂(μ a).prod (μ a)) :=
  HSq.of_orthogonal (fun a => PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)
    (fun x y => PiLp.inner_apply x y) (fun x y => layerForm_apply' K hK x y)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun a => hsq_kerForm (K a) (hK a)

end Layers

/-! ## Banded matrices -/

section Raw

/-- The vectors `d_i e_i`. -/
def rawVec (I : Finset ℤ) (d : ℤ → ℝ) (i : ℤ) : EuclideanSpace ℝ I :=
  if h : i ∈ I then EuclideanSpace.single ⟨i, h⟩ (d i) else 0

theorem norm_rawVec (I : Finset ℤ) (d : ℤ → ℝ) {i : ℤ} (hi : i ∈ I) : ‖rawVec I d i‖ = |d i| := by
  simp [rawVec, hi]

/-- The form with the matrix `N_ij / (2 d_i d_j)`. -/
def rawForm (I : Finset ℤ) (d : ℤ → ℝ) (N : ℤ → ℤ → ℝ) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I →ₗ[ℝ] ℝ :=
  matForm fun i j : I => N i j / (2 * (d i * d j))

theorem rawForm_rawVec (I : Finset ℤ) (d : ℤ → ℝ) (N : ℤ → ℤ → ℝ) {i j : ℤ} (hi : i ∈ I)
    (hj : j ∈ I) (h0 : d i * d j = 0 → N i j = 0) :
    rawForm I d N (rawVec I d i) (rawVec I d j) = N i j / 2 := by
  classical
  rw [rawForm, matForm_apply, Finset.sum_eq_single (⟨i, hi⟩ : I), Finset.sum_eq_single (⟨j, hj⟩ : I)]
  · simp only [rawVec, hi, hj, dite_true, PiLp.single_apply, ite_true]
    by_cases h : d i * d j = 0
    · simp [h0 h]
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      field_simp
  · intro b _ hb; simp [rawVec, hj, hb]
  · simp
  · intro b _ hb; simp [rawVec, hi, hb]
  · simp

/-- If the row `i` of `N` has at most `m_i` entries, all of size `≤ min (c_i) (c_j)`, and
`d_i = √c_i m_i^{1/4} r`, then `N_ij / (2 d_i d_j)` has Hilbert–Schmidt norm `≤ √|I| / (2 r²)`. -/
theorem hsq_rawForm (I : Finset ℤ) (N : ℤ → ℤ → ℝ) (c m : ℤ → ℝ) {r : ℝ} (hr : 0 < r)
    (hN : ∀ i ∈ I, ∀ j ∈ I, N i j = -N j i) (hc : ∀ i ∈ I, ∀ j ∈ I, |N i j| ≤ c i)
    (hm0 : ∀ i ∈ I, 0 < m i) (hm : ∀ i ∈ I, ((I.filter fun j => N i j ≠ 0).card : ℝ) ≤ m i) :
    HSq (rawForm I (fun i => √(c i) * m i ^ (1 / 4 : ℝ) * r) N) (I.card / (4 * r ^ 4)) := by
  refine (hsq_matForm _).mono ?_
  set d : ℤ → ℝ := fun i => √(c i) * m i ^ (1 / 4 : ℝ) * r with hd
  let χ : ℤ → ℤ → ℝ := fun i j => if N i j ≠ 0 then 1 else 0
  have hχ : ∀ i ∈ I, ∀ j ∈ I, χ i j = χ j i := fun i hi j hj => by
    simp only [χ, hN i hi j hj, neg_ne_zero]
  have h1 : ∀ i ∈ I, ∀ j ∈ I, (N i j / (2 * (d i * d j))) ^ 2 ≤
      (χ i j * (m i)⁻¹ + χ i j * (m j)⁻¹) / (8 * r ^ 4) := by
    intro i hi j hj
    have mi := hm0 i hi
    have mj := hm0 j hj
    by_cases h : N i j = 0
    · simp [χ, h]
    have hpos : 0 < |N i j| := abs_pos.2 h
    have ci : 0 < c i := hpos.trans_le (hc i hi j hj)
    have hc' : |N i j| ≤ c j := by rw [hN i hi j hj, abs_neg]; exact hc j hj i hi
    have cj : 0 < c j := hpos.trans_le hc'
    have q4 : ∀ x : ℝ, 0 < x → (x ^ (1 / 4 : ℝ)) ^ 2 = √x := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]; norm_num
    have hdi : d i ^ 2 = c i * √(m i) * r ^ 2 := by
      simp only [hd, mul_pow, Real.sq_sqrt ci.le, q4 _ mi]
    have hdj : d j ^ 2 = c j * √(m j) * r ^ 2 := by
      simp only [hd, mul_pow, Real.sq_sqrt cj.le, q4 _ mj]
    have hN2 : N i j ^ 2 ≤ c i * c j := by
      rw [← sq_abs, sq]
      exact mul_le_mul (hc i hi j hj) hc' (abs_nonneg _) ci.le
    have si : 0 < √(m i) := Real.sqrt_pos.2 mi
    have sj : 0 < √(m j) := Real.sqrt_pos.2 mj
    have h2 : (N i j / (2 * (d i * d j))) ^ 2 ≤ (√(m i))⁻¹ * (√(m j))⁻¹ / (4 * r ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, hdi, hdj, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (√(m i))⁻¹ * (√(m j))⁻¹ * (2 ^ 2 * (c i * √(m i) * r ^ 2 * (c j * √(m j) * r ^ 2))) =
          c i * c j * (4 * r ^ 4) := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hN2 (by positivity)
    refine h2.trans ?_
    have e1 : χ i j = 1 := by simp [χ, h]
    rw [e1, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have e2 : (√(m i))⁻¹ ^ 2 = (m i)⁻¹ := by rw [inv_pow, Real.sq_sqrt mi.le]
    have e3 : (√(m j))⁻¹ ^ 2 = (m j)⁻¹ := by rw [inv_pow, Real.sq_sqrt mj.le]
    rw [← e2, ← e3]
    have e4 := sq_nonneg ((√(m i))⁻¹ - (√(m j))⁻¹)
    have e5 : 0 < r ^ 4 := by positivity
    nlinarith
  have h3 : ∀ i ∈ I, ∑ j ∈ I, χ i j * (m i)⁻¹ ≤ 1 := by
    intro i hi
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one (hm0 i hi)]
    refine le_trans (le_of_eq ?_) (hm i hi)
    simp only [χ, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have h4 : ∑ i ∈ I, ∑ j ∈ I, χ i j * (m i)⁻¹ ≤ I.card :=
    (Finset.sum_le_sum h3).trans (by simp)
  have h5 : ∑ i ∈ I, ∑ j ∈ I, χ i j * (m j)⁻¹ ≤ I.card := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h4
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hχ j hj i hi]
  have h6 : ∑ i : I, ∑ j : I, (N i j / (2 * (d i * d j))) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (N i j / (2 * (d i * d j))) ^ 2 := by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort I]
  rw [h6]
  calc ∑ i ∈ I, ∑ j ∈ I, (N i j / (2 * (d i * d j))) ^ 2
      ≤ ∑ i ∈ I, ∑ j ∈ I, (χ i j * (m i)⁻¹ + χ i j * (m j)⁻¹) / (8 * r ^ 4) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h1 i hi j hj
    _ = (∑ i ∈ I, ∑ j ∈ I, χ i j * (m i)⁻¹ + ∑ i ∈ I, ∑ j ∈ I, χ i j * (m j)⁻¹) / (8 * r ^ 4) := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (I.card + I.card) / (8 * r ^ 4) := by gcongr
    _ = _ := by field_simp; ring

end Raw

end Bost.An

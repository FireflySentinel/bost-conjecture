module

public import Bost.Lafforgue.Geometry.Polar

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mult (O : Matrix ι ι ℝ) (m : ι → ι → ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun V := O * Matrix.of (fun k l => m k l * (Oᵀ * V * O) k l) * Oᵀ
  map_add' V V' := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext k l
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.of_apply, Matrix.add_apply]
    ring
  map_smul' c V := by
    rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext k l
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring

omit [DecidableEq ι] in
theorem mult_apply (O : Matrix ι ι ℝ) (m : ι → ι → ℝ) (V : Matrix ι ι ℝ) :
    mult O m V = O * Matrix.of (fun k l => m k l * (Oᵀ * V * O) k l) * Oᵀ := rfl

omit [DecidableEq ι] in
theorem mult_sub (O : Matrix ι ι ℝ) (m m' : ι → ι → ℝ) (V : Matrix ι ι ℝ) :
    mult O m V - mult O m' V = mult O (fun k l => m k l - m' k l) V := by
  rw [mult_apply, mult_apply, mult_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext k l
  simp only [Matrix.of_apply, Matrix.sub_apply]
  ring

theorem norm_conj_transpose {O : Matrix ι ι ℝ} (h2 : O * Oᵀ = 1) (V : Matrix ι ι ℝ) :
    ‖Oᵀ * V * O‖ = ‖V‖ := by
  have := frob_norm_conj_orth (O := Oᵀ) (A := V) (by rw [Matrix.transpose_transpose]; exact h2)
  rwa [Matrix.transpose_transpose] at this

theorem norm_mult_le {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) {m : ι → ι → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ k l, |m k l| ≤ C) (V : Matrix ι ι ℝ) :
    ‖mult O m V‖ ≤ C * ‖V‖ := by
  rw [mult_apply, frob_norm_conj_orth h1, ← norm_conj_transpose h2 V]
  refine frob_norm_le_of_entry hC fun k l => ?_
  rw [Matrix.of_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right (hm k l) (abs_nonneg _)

theorem mult_norm_le_of_mult {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) {m m' : ι → ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k l, |m k l| ≤ C * |m' k l|) (V : Matrix ι ι ℝ) :
    ‖mult O m V‖ ≤ C * ‖mult O m' V‖ := by
  rw [mult_apply, mult_apply]
  exact conj_norm_le_of_mult h1 hC h _

theorem mult_of_conj {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (m : ι → ι → ℝ) (c : Matrix ι ι ℝ) :
    mult O m (O * c * Oᵀ) = O * Matrix.of (fun k l => m k l * c k l) * Oᵀ := by
  have e : Oᵀ * (O * c * Oᵀ) * O = c := by
    rw [show Oᵀ * (O * c * Oᵀ) * O = (Oᵀ * O) * c * (Oᵀ * O) by simp only [Matrix.mul_assoc], h1,
      Matrix.one_mul, Matrix.mul_one]
  rw [mult_apply, e]

theorem mult_conj {P : Matrix ι ι ℝ} (hP : P * Pᵀ = 1) (O : Matrix ι ι ℝ) (m : ι → ι → ℝ)
    (Z : Matrix ι ι ℝ) : mult O m (P * Z * Pᵀ) = P * mult (Pᵀ * O) m Z * Pᵀ := by
  rw [mult_apply, mult_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e : Oᵀ * P * Z * (Pᵀ * O) = Oᵀ * (P * Z * Pᵀ) * O := by simp only [Matrix.mul_assoc]
  rw [e]
  have e2 : ∀ X : Matrix ι ι ℝ, P * (Pᵀ * O * X * (Oᵀ * P)) * Pᵀ = O * X * Oᵀ := fun X => by
    calc P * (Pᵀ * O * X * (Oᵀ * P)) * Pᵀ = (P * Pᵀ) * (O * X * Oᵀ) * (P * Pᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = O * X * Oᵀ := by rw [hP, Matrix.one_mul, Matrix.mul_one]
  rw [e2]

theorem mult_const {O : Matrix ι ι ℝ} (h2 : O * Oᵀ = 1) (c : ℝ) (X : Matrix ι ι ℝ) :
    mult O (fun _ _ => c) X = c • X := by
  rw [mult_apply, show Matrix.of (fun k l => c * (Oᵀ * X * O) k l) = c • (Oᵀ * X * O) by
    ext k l; rfl, Matrix.mul_smul, Matrix.smul_mul, conj_conj h2]

theorem mult_single {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (m : ι → ι → ℝ) (p q : ι) :
    mult O m (O * Matrix.single p q (1 : ℝ) * Oᵀ) = m p q • (O * Matrix.single p q (1 : ℝ) * Oᵀ) := by
  rw [mult_of_conj h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext k l
  rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : p = k ∧ q = l
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [Matrix.single_apply_of_ne (h := h), mul_zero, mul_zero]

theorem mult_ad {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) (b : ι → ℝ)
    (X : Matrix ι ι ℝ) :
    mult O (fun k l => b k - b l) X =
      O * Matrix.diagonal b * Oᵀ * X - X * (O * Matrix.diagonal b * Oᵀ) := by
  conv_rhs => rw [← conj_conj h2 X]
  rw [conj_mul_conj' h1, conj_mul_conj' h1, ← Matrix.sub_mul, ← Matrix.mul_sub, mult_apply]
  congr 2
  ext k l
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem abs_entry_le_norm (c : Matrix ι ι ℝ) (p q : ι) : |c p q| ≤ ‖c‖ := by
  have h : |c p q| ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [sq_abs, frob_norm_sq]
    exact (Finset.single_le_sum (f := fun l => c p l ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun k => ∑ l, c k l ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ p))
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem mult_lip {O O' : Matrix ι ι ℝ} {a b : ι → ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1)
    (h1' : O'ᵀ * O' = 1) (h2' : O' * O'ᵀ = 1) {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (V : Matrix ι ι ℝ) :
    ‖mult O (fun k l => f (a k - a l)) V - mult O' (fun k l => f (b k - b l)) V‖ ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * L *
        ‖O * Matrix.diagonal a * Oᵀ - O' * Matrix.diagonal b * O'ᵀ‖ * ‖V‖ := by
  set A := O * Matrix.diagonal a * Oᵀ with hA
  set B := O' * Matrix.diagonal b * O'ᵀ with hB
  set X : ι → ι → Matrix ι ι ℝ := fun p q => O * Matrix.single p q (1 : ℝ) * Oᵀ with hX
  set c := Oᵀ * V * O with hc
  have hc' : c = ∑ p, ∑ q, c p q • Matrix.single p q (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single c]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hV : V = ∑ p, ∑ q, c p q • X p q := by
    calc V = O * c * Oᵀ := (conj_conj h2 V).symm
      _ = O * (∑ p, ∑ q, c p q • Matrix.single p q (1 : ℝ)) * Oᵀ := by rw [← hc']
      _ = ∑ p, ∑ q, c p q • X p q := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hX]
  have hXn : ∀ p q, ‖X p q‖ = 1 := fun p q => by
    rw [hX, frob_norm_conj_orth h1]
    have h' : ‖Matrix.single p q (1 : ℝ)‖ ^ 2 = 1 := by
      rw [frob_norm_sq, Finset.sum_eq_single p, Finset.sum_eq_single q]
      · rw [Matrix.single_apply_same]
        norm_num
      · intro l _ hl
        rw [Matrix.single_apply_of_ne (h := fun h => hl h.2.symm)]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ q) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.single_apply_of_ne (h := fun h => hk h.1.symm)]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ p) h
    have h0 := norm_nonneg (Matrix.single p q (1 : ℝ))
    nlinarith
  have hY : ∀ p q, ‖mult O (fun k l => f (a k - a l)) (X p q) -
      mult O' (fun k l => f (b k - b l)) (X p q)‖ ≤ 2 * L * ‖A - B‖ := fun p q => by
    have e1 : mult O (fun k l => f (a k - a l)) (X p q) -
        mult O' (fun k l => f (b k - b l)) (X p q) =
        mult O' (fun k l => f (a p - a q) - f (b k - b l)) (X p q) := by
      rw [hX, mult_single h1, ← mult_const h2' (f (a p - a q)), mult_sub]
    have e2 : A * X p q - X p q * A - (B * X p q - X p q * B) =
        mult O' (fun k l => (a p - a q) - (b k - b l)) (X p q) := by
      rw [← mult_ad h1 h2, ← mult_ad h1' h2', hX, mult_single h1, ← mult_const h2', mult_sub]
    rw [e1]
    refine (mult_norm_le_of_mult h1' hL (fun k l => hf _ _) _).trans ?_
    rw [← e2]
    have e3 : A * X p q - X p q * A - (B * X p q - X p q * B) =
        (A - B) * X p q - X p q * (A - B) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e3]
    have n1 : ‖(A - B) * X p q‖ ≤ ‖A - B‖ := by
      refine (Matrix.frobenius_norm_mul _ _).trans (le_of_eq ?_)
      rw [hXn, mul_one]
    have n2 : ‖X p q * (A - B)‖ ≤ ‖A - B‖ := by
      refine (Matrix.frobenius_norm_mul _ _).trans (le_of_eq ?_)
      rw [hXn, one_mul]
    have := norm_sub_le ((A - B) * X p q) (X p q * (A - B))
    nlinarith
  have hT : mult O (fun k l => f (a k - a l)) V - mult O' (fun k l => f (b k - b l)) V =
      ∑ p, ∑ q, c p q • (mult O (fun k l => f (a k - a l)) (X p q) -
        mult O' (fun k l => f (b k - b l)) (X p q)) := by
    conv_lhs => rw [hV]
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [hT]
  have hcV : ‖c‖ = ‖V‖ := norm_conj_transpose h2 V
  have hK : 0 ≤ 2 * L * ‖A - B‖ := by positivity
  calc ‖∑ p, ∑ q, c p q • (mult O (fun k l => f (a k - a l)) (X p q) -
        mult O' (fun k l => f (b k - b l)) (X p q))‖
      ≤ ∑ p, ‖∑ q, c p q • (mult O (fun k l => f (a k - a l)) (X p q) -
        mult O' (fun k l => f (b k - b l)) (X p q))‖ := norm_sum_le _ _
    _ ≤ ∑ p, ∑ q, ‖c p q • (mult O (fun k l => f (a k - a l)) (X p q) -
        mult O' (fun k l => f (b k - b l)) (X p q))‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ ≤ ∑ p : ι, ∑ q : ι, ‖V‖ * (2 * L * ‖A - B‖) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_smul, Real.norm_eq_abs, ← hcV]
        exact mul_le_mul (abs_entry_le_norm c p q) (hY p q) (norm_nonneg _) (norm_nonneg _)
    _ = 2 * (Fintype.card ι : ℝ) ^ 2 * L * ‖A - B‖ * ‖V‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

noncomputable def hmul (s δ : ℝ) : ℝ := s * shc (s * δ) / shc δ

theorem hmul_abs {s : ℝ} (hs : 0 ≤ s) (δ : ℝ) : hmul s |δ| = hmul s δ := by
  unfold hmul
  rw [show s * |δ| = |s * δ| by rw [abs_mul, abs_of_nonneg hs], shc_abs, shc_abs]

theorem abs_hmul_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (δ : ℝ) : |hmul s δ| ≤ 1 := by
  unfold hmul
  have h1 := shc_pos δ
  have h2 := shc_pos (s * δ)
  rw [abs_of_nonneg (by positivity), div_le_one h1]
  have h3 : shc (s * δ) ≤ shc δ :=
    shc_le_shc (by rw [abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg δ])
  nlinarith

theorem hmul_close {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (δ : ℝ) :
    |hmul s δ - Real.exp (-((1 - s) * |δ|))| ≤ 1 - s := by
  rw [← hmul_abs hs0]
  set e := |δ| with he
  have he0 : 0 ≤ e := abs_nonneg δ
  rcases he0.eq_or_lt with h0 | hpos
  · rw [← h0, hmul, mul_zero, shc_zero, mul_zero, neg_zero, Real.exp_zero, div_one, mul_one,
      abs_sub_comm, abs_of_nonneg (by linarith)]
  rcases hs0.eq_or_lt with hs | hs
  · rw [← hs, hmul, zero_mul, zero_div, zero_sub, abs_neg, sub_zero, one_mul,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  have hse : 0 < s * e := mul_pos hs hpos
  have hsh : 0 < Real.sinh e := Real.sinh_pos_iff.mpr hpos
  have hm : hmul s e = Real.sinh (s * e) / Real.sinh e := by
    rw [hmul, shc_of_ne hse.ne', shc_of_ne hpos.ne']
    field_simp
  rw [hm]
  set E := Real.exp (-((1 - s) * e)) with hE
  have e1 : E * Real.exp e = Real.exp (s * e) := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  have e2 : E * Real.exp (-e) = Real.exp (-(s * e)) * Real.exp (-(2 * ((1 - s) * e))) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hdiff : E * Real.sinh e - Real.sinh (s * e) =
      (Real.exp (-(s * e)) - Real.exp (-(s * e)) * Real.exp (-(2 * ((1 - s) * e)))) / 2 := by
    rw [Real.sinh_eq, Real.sinh_eq]
    linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2
  have hA := Real.exp_pos (-(s * e))
  have hA1 : Real.exp (-(s * e)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hB1 : Real.exp (-(2 * ((1 - s) * e))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hB2 := Real.add_one_le_exp (-(2 * ((1 - s) * e)))
  have hlow : 0 ≤ E * Real.sinh e - Real.sinh (s * e) := by
    rw [hdiff]
    have : 0 ≤ Real.exp (-(s * e)) * (1 - Real.exp (-(2 * ((1 - s) * e)))) :=
      mul_nonneg hA.le (by linarith)
    linarith
  have hsinh : e ≤ Real.sinh e := Real.self_le_sinh_iff.mpr hpos.le
  have hup : E * Real.sinh e - Real.sinh (s * e) ≤ (1 - s) * Real.sinh e := by
    rw [hdiff]
    have : Real.exp (-(s * e)) * (1 - Real.exp (-(2 * ((1 - s) * e)))) ≤
        2 * ((1 - s) * e) := by
      have h3 : 1 - Real.exp (-(2 * ((1 - s) * e))) ≤ 2 * ((1 - s) * e) := by linarith
      have h4 : 0 ≤ 1 - Real.exp (-(2 * ((1 - s) * e))) := by linarith
      nlinarith
    nlinarith
  have hq : E - Real.sinh (s * e) / Real.sinh e =
      (E * Real.sinh e - Real.sinh (s * e)) / Real.sinh e := by
    field_simp
  rw [abs_sub_comm, hq, abs_of_nonneg (div_nonneg hlow hsh.le), div_le_iff₀ hsh]
  exact hup

theorem exp_neg_abs_lip {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    |Real.exp (-(r * |x|)) - Real.exp (-(r * |y|))| ≤ r * |x - y| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := fun a b hab hb => by
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have h4 := Real.exp_pos b
    rw [h2]
    nlinarith
  have hxy : abs (r * |x| - r * |y|) ≤ r * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hr
  have hx : 0 ≤ r * |x| := mul_nonneg hr (abs_nonneg x)
  have hy : 0 ≤ r * |y| := mul_nonneg hr (abs_nonneg y)
  have main : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → |Real.exp (-X) - Real.exp (-Y)| ≤ |X - Y| := by
    intro X Y hX hY
    rcases le_total X Y with h | h
    · have := key (-Y) (-X) (by linarith) (by linarith)
      have h1 : Real.exp (-Y) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (by linarith : X - Y ≤ 0)]
      linarith
    · have := key (-X) (-Y) (by linarith) (by linarith)
      have h1 : Real.exp (-X) ≤ Real.exp (-Y) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (by linarith : Real.exp (-X) - Real.exp (-Y) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ X - Y)]
      linarith
  exact (main _ _ hx hy).trans hxy

theorem frameL_smul_smul {Y : Matrix ι ι ℝ} {O : Matrix ι ι ℝ} {a : ι → ℝ} (h1 : Oᵀ * O = 1)
    (h2 : O * Oᵀ = 1) (hY : Y = O * Matrix.diagonal a * Oᵀ) (s : ℝ) (W : Matrix ι ι ℝ) :
    frameL (s • Y) (s • W) = mult O (fun k l => hmul s (a k - a l)) (frameL Y W) := by
  rw [hY, smul_conj_diag, frameL_spectral h1 h2, frameL_spectral h1 h2, mult_of_conj h1]
  congr 2
  ext k l
  simp only [Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hp := shc_pos (a k - a l)
  rw [hmul, ← mul_sub]
  field_simp

end Bost.Lafforgue.Geometry

import Bost.An.Grass
import Bost.An.Pf.HS

/-!
# Coefficients of products of one- and two-forms

The coefficient of `dv_I` in a product of `|I|` one-forms is a determinant.
Combining this identity with Hilbert–Schmidt factorization bounds the coefficients of
products of distinct two-forms.
-/

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace Bost.An

/-- The coefficient of a product of one-forms. -/
theorem prod_oneForm_apply {n : ℕ} (c : Fin n → ℤ → ℝ) (I : Finset ℤ) (hI : I.card = n) :
    (List.ofFn fun a => Gr.oneForm (c a)).prod I =
      (Matrix.of fun a i => c a (I.orderEmbOfFin hI i)).det := by
  induction n generalizing I with
  | zero =>
    rw [Finset.card_eq_zero] at hI
    subst hI
    simp [Gr.one_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Gr.oneForm_mul_apply, Matrix.det_succ_row_zero]
    set f := I.orderEmbOfFin hI with hf
    have himg : I = Finset.univ.image f := (Finset.image_orderEmbOfFin_univ I hI).symm
    have hsum : ∀ g : ℤ → ℝ, ∑ i ∈ I, g i = ∑ j, g (f j) := fun g => by
      conv_lhs => rw [himg]
      exact Finset.sum_image fun x _ y _ h => f.injective h
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : f j ∈ I := Finset.orderEmbOfFin_mem I hI j
    have hc : (I.erase (f j)).card = n := by rw [Finset.card_erase_of_mem hmem, hI]; rfl
    have h1 : (I.filter (· < f j)).card = (j : ℕ) := by
      have : I.filter (· < f j) = (Finset.Iio j).map f.toEmbedding := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
        constructor
        · rintro ⟨hi, hlt⟩
          rw [himg] at hi
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hi
          exact ⟨l, f.lt_iff_lt.1 hlt, rfl⟩
        · rintro ⟨l, hl, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem I hI l, f.lt_iff_lt.2 hl⟩
      rw [this, Finset.card_map, Fin.card_Iio]
    have h2 : (fun i => f (j.succAbove i)) = (I.erase (f j)).orderEmbOfFin hc := by
      refine Finset.orderEmbOfFin_unique hc (fun x => ?_) fun x y hxy =>
        f.strictMono (Fin.strictMono_succAbove j hxy)
      exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne j x (f.injective h),
        Finset.orderEmbOfFin_mem I hI _⟩
    rw [h1, ih (fun a => c a.succ) _ hc, zsmul_eq_mul, ← mul_assoc]
    congr 2
    · push_cast; rfl
    · ext a i
      simp only [Matrix.of_apply, Matrix.submatrix_apply]
      rw [← h2]

/-- Hadamard's bound for a product of one-forms. -/
theorem abs_prod_oneForm_le {n : ℕ} (c : Fin n → ℤ → ℝ) (I : Finset ℤ) (hI : I.card = n)
    (D : Fin n → ℝ) (hD : ∀ a, 0 ≤ D a) (h : ∀ a, ∑ i ∈ I, c a i ^ 2 ≤ D a ^ 2) :
    |(List.ofFn fun a => Gr.oneForm (c a)).prod I| ≤ ∏ a, D a := by
  rw [prod_oneForm_apply c I hI]
  refine abs_det_le_prod _ D hD fun a => ?_
  refine le_trans (le_of_eq ?_) (h a)
  simp only [Matrix.of_apply]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I hI]
  rw [Finset.sum_image fun x _ y _ h => (I.orderEmbOfFin hI).injective h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-form `∑ ⟪w, X_i⟫ dv_i`. -/
def vf (X : ℤ → E) (w : E) : Gr ℝ := Gr.oneForm fun i => ⟪w, X i⟫

theorem abs_prod_vf_le (X : ℤ → E) (L : List E) (I : Finset ℤ) (hI : I.card = L.length) :
    |(L.map (vf X)).prod I| ≤ (L.map norm).prod * ∏ i ∈ I, ‖X i‖ := by
  obtain ⟨n, w, rfl⟩ : ∃ (n : ℕ) (w : Fin n → E), L = List.ofFn w := ⟨_, _, (List.ofFn_get L).symm⟩
  rw [List.length_ofFn] at hI
  have h1 : (List.ofFn w).map (vf X) = List.ofFn fun a => Gr.oneForm fun i => ⟪w a, X i⟫ := by
    rw [List.map_ofFn]; rfl
  have h2 : ((List.ofFn w).map norm).prod = ∏ a, ‖w a‖ := by
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  have h3 : ∏ i ∈ I, ‖X i‖ = ∏ j, ‖X (I.orderEmbOfFin hI j)‖ := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ I hI]
    exact Finset.prod_image fun x _ y _ h => (I.orderEmbOfFin hI).injective h
  rw [h1, prod_oneForm_apply _ I hI, h2, h3]
  exact abs_det_inner_le w fun j => X (I.orderEmbOfFin hI j)

/-- A two-form only sees the entries above the diagonal. -/
theorem twoForm_congr {M M' : ℤ → ℤ → ℝ} {I : Finset ℤ}
    (h : ∀ i ∈ I, ∀ j ∈ I, i < j → M i j = M' i j) : Gr.twoForm M I = Gr.twoForm M' I := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hij
  · exact h i hi j hj hij.1
  · rfl

theorem twoForm_sum {ι : Type*} (S : Finset ι) (M : ι → ℤ → ℤ → ℝ) :
    Gr.twoForm (fun i j => ∑ p ∈ S, M p i j) = ∑ p ∈ S, Gr.twoForm (M p) := by
  ext I
  simp only [Gr.sum_apply, Gr.twoForm_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · simp

/-- The induction behind the bounds for products of two-forms: a product of one-forms followed by a
product of two-forms, each of which is (on `I`) a sum of `∑ ‖u_p‖‖e_p‖ ≤ T` products. -/
theorem abs_prod_aux {σ : Type*} (X : ℤ → E) (I : Finset ℤ) (M : σ → ℤ → ℤ → ℝ) (T : σ → ℝ) {k : ℕ}
    (ss : List σ)
    (h : ∀ s ∈ ss, ∃ u e : Fin k → E, (∀ i ∈ I, ∀ j ∈ I, i < j →
      M s i j = ∑ p, (⟪u p, X i⟫ * ⟪e p, X j⟫ - ⟪u p, X j⟫ * ⟪e p, X i⟫)) ∧
        ∑ p, ‖u p‖ * ‖e p‖ ≤ T s) (L : List E) (hI : I.card = L.length + 2 * ss.length) :
    |((L.map (vf X)).prod * (ss.map fun s => Gr.twoForm (M s)).prod) I| ≤
      (L.map norm).prod * (ss.map T).prod * ∏ i ∈ I, ‖X i‖ := by
  induction ss generalizing L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact abs_prod_vf_le X L I (by simpa using hI)
  | cons s ss ih =>
    obtain ⟨u, e, hM, hT⟩ := h s (by simp)
    have hX : 0 ≤ ∏ i ∈ I, ‖X i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hL : 0 ≤ (L.map norm).prod := List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
    have hTn : 0 ≤ (ss.map T).prod := List.prod_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, e, -, hT⟩ := h y (by simp [hy])
      exact (Finset.sum_nonneg fun _ _ => by positivity).trans hT
    set R := (ss.map fun s => Gr.twoForm (M s)).prod with hR
    have h1 : ((L.map (vf X)).prod * (Gr.twoForm (M s) * R)) I =
        ((L.map (vf X)).prod * ((∑ p, vf X (u p) * vf X (e p)) * R)) I := by
      refine Gr.mul_congr (fun _ _ => rfl) fun J hJ => Gr.mul_congr (fun J' hJ' => ?_) fun _ _ => rfl
      simp only [vf, Gr.oneForm_mul_oneForm]
      rw [← twoForm_sum]
      exact twoForm_congr fun i hi j hj hij => hM i (hJ (hJ' hi)) j (hJ (hJ' hj)) hij
    have h2 : (L.map (vf X)).prod * ((∑ p, vf X (u p) * vf X (e p)) * R) =
        ∑ p, ((L ++ [u p, e p]).map (vf X)).prod * R := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [List.prod_append, mul_assoc]
    rw [List.map_cons, List.prod_cons, ← hR, h1, h2, Gr.sum_apply]
    calc |∑ p, (((L ++ [u p, e p]).map (vf X)).prod * R) I|
        ≤ ∑ p, |(((L ++ [u p, e p]).map (vf X)).prod * R) I| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ((L ++ [u p, e p]).map norm).prod * (ss.map T).prod * ∏ i ∈ I, ‖X i‖ := by
          refine Finset.sum_le_sum fun p _ => ih (fun t ht => h t (by simp [ht])) _ ?_
          simp only [List.length_append, List.length_cons, List.length_nil] at hI ⊢
          omega
      _ = (∑ p, ‖u p‖ * ‖e p‖) * ((L.map norm).prod * (ss.map T).prod * ∏ i ∈ I, ‖X i‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil]
          ring
      _ ≤ T s * ((L.map norm).prod * (ss.map T).prod * ∏ i ∈ I, ‖X i‖) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by rw [List.map_cons, List.prod_cons]; ring

/-- (8.1): the coefficient of `dv_I` in a product of two-forms `∑ B_s(X_i, X_j) dv_i dv_j`, where
`‖B_s‖_HS ≤ √q_s`. -/
theorem abs_prod_twoForm_le {σ : Type*} (ss : List σ) (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (X : ℤ → E) (B : σ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : σ → ℝ) (hq : ∀ s ∈ ss, 0 ≤ q s)
    (hB : ∀ s ∈ ss, HSq (B s) (q s)) (M : σ → ℤ → ℤ → ℝ)
    (hM : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, i < j → M s i j = B s (X i) (X j) - B s (X j) (X i)) :
    |(ss.map fun s => Gr.twoForm (M s)).prod I| ≤
      (∏ i ∈ I, ‖X i‖) * (ss.map fun s => √I.card * √(q s)).prod := by
  have h := abs_prod_aux X I M (fun s => √I.card * √(q s)) (k := I.card) ss (fun s hs => ?_) []
    (by simpa using hI)
  · simpa [mul_comm] using h
  · obtain ⟨u, e, h1, h2⟩ := (hB s hs).decomp (hq s hs) fun a => X (I.orderEmbOfFin rfl a)
    refine ⟨u, e, fun i hi j hj hij => ?_, h2⟩
    have hs : ∀ i ∈ I, ∃ a, I.orderEmbOfFin rfl a = i := fun i hi => by
      rw [← Finset.image_orderEmbOfFin_univ I rfl] at hi
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hi
      exact ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := hs i hi
    obtain ⟨b, rfl⟩ := hs j hj
    rw [hM s ‹_› _ hi _ hj hij, h1, h1, ← Finset.sum_sub_distrib]

end Bost.An

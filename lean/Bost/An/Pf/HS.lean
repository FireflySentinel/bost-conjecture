import Mathlib

/-!
# Bilinear forms with a Hilbert–Schmidt bound, and Hadamard's inequality

`HSq B q` says that the bilinear form `B` on a real inner product space has Hilbert–Schmidt norm at
most `√q`; it is phrased through the pairing of `B` with finite tensors `∑ x_r ⊗ y_r`.
-/

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace Bost.An

/-! ## Hadamard -/

/-- Hadamard's inequality for real square matrices. -/
theorem abs_det_le_prod {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, ∑ j, A i j ^ 2 ≤ c i ^ 2) : |A.det| ≤ ∏ i, c i := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) := ⟨finrank_euclideanSpace_fin⟩
  let o := b.toBasis.orientation
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i => WithLp.toLp 2 (A i)
  have h1 : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have h2 := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b, h1] at h2
  refine h2.trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨hc i, ?_⟩
  simpa [v] using h i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finitely many vectors have an orthogonal system of vectors of length `0` or `1` in which they can
be expanded. -/
theorem exists_frame {k : ℕ} (x : Fin k → E) : ∃ e : Fin k → E,
    (∀ p q, p ≠ q → ⟪e p, e q⟫ = 0) ∧ (∀ p, ⟪e p, e p⟫ ≤ 1) ∧
      (∀ i, x i = ∑ p, ⟪e p, x i⟫ • e p) ∧ ∀ i j, ⟪x i, x j⟫ = ∑ p, ⟪e p, x i⟫ * ⟪e p, x j⟫ := by
  classical
  let e := InnerProductSpace.gramSchmidtNormed ℝ x
  have h0 : ∀ p q, p ≠ q → ⟪e p, e q⟫ = 0 := by
    intro p q hpq
    simp only [e, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ x hpq, mul_zero]
  have h1 : ∀ p, e p = 0 ∨ ⟪e p, e p⟫ = 1 := by
    intro p
    by_cases hp : e p = 0
    · exact Or.inl hp
    · right
      rw [real_inner_self_eq_norm_sq, InnerProductSpace.gramSchmidtNormed_unit_length' hp]
      norm_num
  have h2 : ∀ i, x i = ∑ p, ⟪e p, x i⟫ • e p := by
    intro i
    have hmem : x i ∈ Submodule.span ℝ (Set.range e) := by
      rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
      exact Submodule.subset_span ⟨i, rfl⟩
    generalize x i = z at hmem
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, rfl⟩ := hy
      rw [Finset.sum_eq_single q (fun p _ hp => by rw [h0 p q hp, zero_smul]) (by simp)]
      rcases h1 q with h | h
      · simp [h]
      · rw [h, one_smul]
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      rw [← hy, ← hz]
    | smul a y _ hy =>
      simp only [inner_smul_right, mul_smul]
      rw [← Finset.smul_sum, ← hy]
  refine ⟨e, h0, fun p => ?_, h2, fun i j => ?_⟩
  · rcases h1 p with h | h
    · simp [h]
    · exact h.le
  · conv_lhs => rw [h2 i]
    rw [sum_inner]
    simp [inner_smul_left]

/-- Bessel's inequality. -/
theorem bessel {k : ℕ} {e : Fin k → E} (h0 : ∀ p q, p ≠ q → ⟪e p, e q⟫ = 0)
    (h1 : ∀ p, ⟪e p, e p⟫ ≤ 1) (w : E) : ∑ p, ⟪e p, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := w - ∑ p, ⟪e p, w⟫ • e p)
  have h2 : ⟪∑ p, ⟪e p, w⟫ • e p, ∑ p, ⟪e p, w⟫ • e p⟫ = ∑ p, ⟪e p, w⟫ ^ 2 * ⟪e p, e p⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum, Finset.sum_eq_single p (fun q _ hq => by
      rw [inner_smul_left, inner_smul_right, h0 p q hq.symm]; simp) (by simp)]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have h3 : ⟪w, ∑ p, ⟪e p, w⟫ • e p⟫ = ∑ p, ⟪e p, w⟫ ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_right, real_inner_comm, sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h2,
    real_inner_comm w (∑ p, ⟪e p, w⟫ • e p), h3,
    real_inner_self_eq_norm_sq] at h
  have h4 : ∑ p, ⟪e p, w⟫ ^ 2 * ⟪e p, e p⟫ ≤ ∑ p, ⟪e p, w⟫ ^ 2 :=
    Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (sq_nonneg _) (h1 p)
  linarith

/-- Hadamard's inequality for a matrix of inner products. -/
theorem abs_det_inner_le {k : ℕ} (w x : Fin k → E) :
    |(Matrix.of fun a i => ⟪w a, x i⟫).det| ≤ (∏ a, ‖w a‖) * ∏ i, ‖x i‖ := by
  obtain ⟨e, h0, h1, h2, -⟩ := exists_frame x
  have hm : (Matrix.of fun a i => ⟪w a, x i⟫) =
      (Matrix.of fun a p => ⟪e p, w a⟫) * (Matrix.of fun i p => ⟪e p, x i⟫).transpose := by
    ext a i
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    conv_lhs => rw [h2 i]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_right, real_inner_comm (e p) (w a), mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_transpose, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · exact abs_det_le_prod _ _ (fun _ => norm_nonneg _) fun a => bessel h0 h1 (w a)
  · exact abs_det_le_prod _ _ (fun _ => norm_nonneg _) fun a => bessel h0 h1 (x a)

/-! ## Hilbert–Schmidt forms -/

/-- The squared length of the tensor `∑ x_r ⊗ y_r`. -/
def tensorSq {n : ℕ} (x y : Fin n → E) : ℝ := ∑ r, ∑ s, ⟪x r, x s⟫ * ⟪y r, y s⟫

theorem tensorSq_cross_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
    (x : Fin n → E) (y : Fin n → F) : 0 ≤ ∑ r, ∑ s, ⟪x r, x s⟫ * ⟪y r, y s⟫ := by
  obtain ⟨e, -, -, -, h⟩ := exists_frame y
  have : ∑ r, ∑ s, ⟪x r, x s⟫ * ⟪y r, y s⟫ =
      ∑ p, ⟪∑ r, ⟪e p, y r⟫ • x r, ∑ r, ⟪e p, y r⟫ • x r⟫ := by
    simp only [h, Finset.mul_sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  exact Finset.sum_nonneg fun p _ => real_inner_self_nonneg

theorem tensorSq_nonneg {n : ℕ} (x y : Fin n → E) : 0 ≤ tensorSq x y := tensorSq_cross_nonneg x y

/-- The bilinear form `B` has Hilbert–Schmidt norm at most `√q`. -/
def HSq (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → E), (∑ r, B (x r) (y r)) ^ 2 ≤ q * tensorSq x y

namespace HSq
variable {B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q q' : ℝ}

theorem mono (h : HSq B q) (hq : q ≤ q') : HSq B q' := fun n x y =>
  (h n x y).trans (mul_le_mul_of_nonneg_right hq (tensorSq_nonneg x y))

theorem smul (h : HSq B q) (c : ℝ) : HSq (c • B) (c ^ 2 * q) := fun n x y => by
  simp only [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n x y) (sq_nonneg c)

/-- The triangle inequality. -/
theorem add {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : HSq B (a ^ 2)) (h' : HSq B' (a' ^ 2)) :
    HSq (B + B') ((a + a') ^ 2) := fun n x y => by
  have ht := tensorSq_nonneg x y
  simp only [LinearMap.add_apply, Finset.sum_add_distrib]
  have e : ∀ c : ℝ, c ^ 2 * tensorSq x y = (c * √(tensorSq x y)) ^ 2 := fun c => by
    rw [mul_pow, Real.sq_sqrt ht]
  have h1 := h n x y
  have h2 := h' n x y
  rw [e, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ a * √(tensorSq x y))] at h1
  rw [e, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ a' * √(tensorSq x y))] at h2
  rw [e, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (a + a') * √(tensorSq x y)), add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Signed combinations. -/
theorem sum {ι : Type*} (S : Finset ι) {B : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (h : ∀ i ∈ S, HSq (B i) (a i ^ 2)) :
    HSq (∑ i ∈ S, B i) ((∑ i ∈ S, a i) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n x y; simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine add (ha i (by simp)) (Finset.sum_nonneg fun j hj => ha j (by simp [hj]))
      (h i (by simp)) (ih (fun j hj => ha j (by simp [hj])) fun j hj => h j (by simp [hj]))

/-- On an orthogonal system of vectors of length at most one. -/
theorem sum_sq_le (h : HSq B q) (hq : 0 ≤ q) {k : ℕ} {e : Fin k → E}
    (h0 : ∀ p q, p ≠ q → ⟪e p, e q⟫ = 0) (h1 : ∀ p, ⟪e p, e p⟫ ≤ 1) :
    ∑ p, ∑ r, B (e p) (e r) ^ 2 ≤ q := by
  set S := ∑ p, ∑ r, B (e p) (e r) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => sq_nonneg _
  let y : Fin k → E := fun p => ∑ r, B (e p) (e r) • e r
  have hy : ∀ p, ⟪y p, y p⟫ ≤ ∑ r, B (e p) (e r) ^ 2 := by
    intro p
    simp only [y]
    rw [sum_inner]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [inner_sum, Finset.sum_eq_single r (fun s _ hs => by
      rw [inner_smul_left, inner_smul_right, h0 r s hs.symm]; simp) (by simp)]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    nlinarith [h1 r, sq_nonneg (B (e p) (e r))]
  have h2 := h k e y
  have h3 : ∑ p, B (e p) (y p) = S := by
    simp only [y, map_sum, map_smul, smul_eq_mul, hS, sq]
  have h4 : tensorSq e y ≤ S := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_eq_single p (fun s _ hs => by rw [h0 p s hs.symm, zero_mul]) (by simp)]
    exact (mul_le_of_le_one_left real_inner_self_nonneg (h1 p)).trans (hy p)
  rw [h3] at h2
  have h5 : S ^ 2 ≤ q * S := h2.trans (mul_le_mul_of_nonneg_left h4 hq)
  rcases hS0.eq_or_lt with h6 | h6
  · rw [← h6]; exact hq
  · nlinarith

/-- A form restricted to `k` vectors is a sum of `k` products with summable lengths. -/
theorem decomp (h : HSq B q) (hq : 0 ≤ q) {k : ℕ} (x : Fin k → E) : ∃ u e : Fin k → E,
    (∀ i j, B (x i) (x j) = ∑ p, ⟪u p, x i⟫ * ⟪e p, x j⟫) ∧
      ∑ p, ‖u p‖ * ‖e p‖ ≤ √k * √q := by
  obtain ⟨e, h0, h1, h2, -⟩ := exists_frame x
  let u : Fin k → E := fun p => ∑ r, B (e r) (e p) • e r
  refine ⟨u, e, fun i j => ?_, ?_⟩
  · have e1 : ∀ p, ⟪u p, x i⟫ = B (x i) (e p) := by
      intro p
      conv_rhs => rw [h2 i]
      simp only [u, sum_inner, inner_smul_left, conj_trivial, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    conv_lhs => rw [h2 j]
    simp only [e1, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · have hu : ∀ p, ‖u p‖ ^ 2 ≤ ∑ r, B (e r) (e p) ^ 2 := by
      intro p
      rw [← real_inner_self_eq_norm_sq]
      simp only [u]
      rw [sum_inner]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [inner_sum, Finset.sum_eq_single r (fun s _ hs => by
        rw [inner_smul_left, inner_smul_right, h0 r s hs.symm]; simp) (by simp)]
      simp only [inner_smul_left, inner_smul_right, conj_trivial]
      nlinarith [h1 r, sq_nonneg (B (e r) (e p))]
    have he : ∀ p, ‖e p‖ ≤ 1 := fun p => by
      have := h1 p
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (e p)]
    have h3 : ∑ p, ‖u p‖ ^ 2 ≤ q := by
      refine (Finset.sum_le_sum fun p _ => hu p).trans ?_
      rw [Finset.sum_comm]
      exact h.sum_sq_le hq h0 h1
    have h4 : ∑ p, ‖u p‖ * ‖e p‖ ≤ ∑ p, ‖u p‖ :=
      Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (norm_nonneg _) (he p)
    refine h4.trans ?_
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    refine Real.le_sqrt_of_sq_le ?_
    have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := fun p => ‖u p‖)
    rw [Finset.card_univ, Fintype.card_fin] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k))

/-- Finite orthogonal sums. -/
theorem of_orthogonal {Λ : Type*} [Fintype Λ] {F : Λ → Type*} [∀ a, NormedAddCommGroup (F a)]
    [∀ a, InnerProductSpace ℝ (F a)] (π : ∀ a, E →ₗ[ℝ] F a)
    (hπ : ∀ x y, ⟪x, y⟫ = ∑ a, ⟪π a x, π a y⟫) {β : ∀ a, F a →ₗ[ℝ] F a →ₗ[ℝ] ℝ}
    (hB : ∀ x y, B x y = ∑ a, β a (π a x) (π a y)) {q : Λ → ℝ} (hq : ∀ a, 0 ≤ q a)
    (h : ∀ a, HSq (β a) (q a)) : HSq B (∑ a, q a) := fun n x y => by
  classical
  let T : Λ → ℝ := fun a => tensorSq (fun r => π a (x r)) (fun r => π a (y r))
  have hT : ∀ a, 0 ≤ T a := fun a => tensorSq_nonneg _ _
  have h1 : ∑ r, B (x r) (y r) = ∑ a, ∑ r, β a (π a (x r)) (π a (y r)) := by
    simp only [hB]; exact Finset.sum_comm
  have h2 : (∑ a, ∑ r, β a (π a (x r)) (π a (y r))) ^ 2 ≤ (∑ a, q a) * ∑ a, T a :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => hq a) (fun a _ => hT a)
      fun a _ => h a n _ _
  have h3 : ∑ a, T a ≤ tensorSq x y := by
    have e1 : tensorSq x y = ∑ a, ∑ b, ∑ r, ∑ s,
        ⟪π a (x r), π a (x s)⟫ * ⟪π b (y r), π b (y s)⟫ := by
      unfold tensorSq
      simp only [hπ, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [e1]
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (f := fun b => ∑ r, ∑ s,
      ⟪π a (x r), π a (x s)⟫ * ⟪π b (y r), π b (y s)⟫)
      (fun b _ => tensorSq_cross_nonneg _ _) (Finset.mem_univ a)
  rw [h1]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun a _ => hq a))

/-- Orthogonal sums of two spaces. -/
theorem of_orthogonal₂ {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (π : E →ₗ[ℝ] F) (ρ : E →ₗ[ℝ] G)
    (hπ : ∀ x y, ⟪x, y⟫ = ⟪π x, π y⟫ + ⟪ρ x, ρ y⟫) {β : F →ₗ[ℝ] F →ₗ[ℝ] ℝ} {γ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
    (hB : ∀ x y, B x y = β (π x) (π y) + γ (ρ x) (ρ y)) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (h : HSq β q) (h' : HSq γ q') : HSq B (q + q') := fun n x y => by
  have h1 := h n (fun r => π (x r)) fun r => π (y r)
  have h2 := h' n (fun r => ρ (x r)) fun r => ρ (y r)
  set T := tensorSq (fun r => π (x r)) fun r => π (y r) with hT
  set T' := tensorSq (fun r => ρ (x r)) fun r => ρ (y r) with hT'
  have t0 : 0 ≤ T := tensorSq_nonneg _ _
  have t0' : 0 ≤ T' := tensorSq_nonneg _ _
  have h3 : T + T' ≤ tensorSq x y := by
    have c1 := tensorSq_cross_nonneg (fun r => π (x r)) fun r => ρ (y r)
    have c2 := tensorSq_cross_nonneg (fun r => ρ (x r)) fun r => π (y r)
    have : tensorSq x y = T + T' + ((∑ r, ∑ s, ⟪π (x r), π (x s)⟫ * ⟪ρ (y r), ρ (y s)⟫) +
        ∑ r, ∑ s, ⟪ρ (x r), ρ (x s)⟫ * ⟪π (y r), π (y s)⟫) := by
      simp only [hT, hT', tensorSq, hπ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    linarith
  have h4 : (∑ r, β (π (x r)) (π (y r)) + ∑ r, γ (ρ (x r)) (ρ (y r))) ^ 2 ≤ (q + q') * (T + T') := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin 2))
      (r := ![∑ r, β (π (x r)) (π (y r)), ∑ r, γ (ρ (x r)) (ρ (y r))]) (f := ![q, q']) (g := ![T, T'])
      (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    simpa [Fin.sum_univ_two] using this
  simp only [hB, Finset.sum_add_distrib]
  exact h4.trans (mul_le_mul_of_nonneg_left h3 (add_nonneg hq hq'))

end HSq

/-! ## Matrices -/

/-- The form `∑ b_ij x_i y_j` on `ℝ^ι`. -/
def matForm {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, ∑ j, b i j * (x i * y j))
    (fun x x' y => by
      simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun c x y => by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun x y y' => by
      simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun c x y => by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem matForm_apply {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    matForm b x y = ∑ i, ∑ j, b i j * (x i * y j) := rfl

theorem hsq_matForm {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    HSq (matForm b) (∑ i, ∑ j, b i j ^ 2) := fun n x y => by
  have h1 : ∑ r, matForm b (x r) (y r) = ∑ z : ι × ι, b z.1 z.2 * ∑ r, x r z.1 * y r z.2 := by
    simp only [matForm_apply, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have h2 : tensorSq x y = ∑ z : ι × ι, (∑ r, x r z.1 * y r z.2) ^ 2 := by
    simp only [tensorSq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul_sum,
      Fintype.sum_prod_type, sq]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [h1, h2, ← Fintype.sum_prod_type' (f := fun i j => b i j ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ## `L²` kernels -/

section Kernel
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem inner_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ a, f a * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem norm_toLp_sq {f : α → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [sq]

variable [SFinite μ]

theorem memLp_tensor {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z : α × α => f z.1 * g z.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : α × α => f z.1 * g z.2) (μ.prod μ) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  simp only [mul_pow]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

/-- The form `∫∫ K(a,b) f(a) g(b)` on `L²`. -/
def kerForm (K : α × α → ℝ) (hK : MemLp K 2 (μ.prod μ)) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
  have hi : ∀ f g : Lp ℝ 2 μ, Integrable (fun z : α × α => K z * (f z.1 * g z.2)) (μ.prod μ) :=
    fun f g => hK.integrable_mul (memLp_tensor (Lp.memLp f) (Lp.memLp g))
  LinearMap.mk₂ ℝ (fun f g => ∫ z, K z * (f z.1 * g z.2) ∂(μ.prod μ))
    (fun f f' g => by
      rw [← integral_add (hi _ _) (hi _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f f')] with z h
      rw [h, Pi.add_apply]; ring)
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with z h
      rw [h, Pi.smul_apply, smul_eq_mul]; ring)
    (fun f g g' => by
      rw [← integral_add (hi _ _) (hi _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g g')] with z h
      rw [h, Pi.add_apply]; ring)
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with z h
      rw [h, Pi.smul_apply, smul_eq_mul]; ring)

theorem kerForm_apply (K : α × α → ℝ) (hK : MemLp K 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    kerForm K hK f g = ∫ z, K z * (f z.1 * g z.2) ∂(μ.prod μ) := rfl

theorem kerForm_toLp (K : α × α → ℝ) (hK : MemLp K 2 (μ.prod μ)) {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kerForm K hK (hf.toLp f) (hg.toLp g) = ∫ z, K z * (f z.1 * g z.2) ∂(μ.prod μ) := by
  rw [kerForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae hg.coeFn_toLp] with z h1 h2
  rw [h1, h2]

theorem hsq_kerForm (K : α × α → ℝ) (hK : MemLp K 2 (μ.prod μ)) :
    HSq (kerForm K hK) (∫ z, K z ^ 2 ∂(μ.prod μ)) := fun n x y => by
  have hm : ∀ r, MemLp (fun z : α × α => x r z.1 * y r z.2) 2 (μ.prod μ) := fun r =>
    memLp_tensor (Lp.memLp (x r)) (Lp.memLp (y r))
  have hT : MemLp (fun z : α × α => ∑ r, x r z.1 * y r z.2) 2 (μ.prod μ) :=
    memLp_finsetSum _ fun r _ => hm r
  have h1 : ∑ r, kerForm K hK (x r) (y r) = ⟪hK.toLp K, hT.toLp _⟫ := by
    rw [inner_toLp]
    simp only [kerForm_apply, Finset.mul_sum]
    exact (integral_finsetSum _ fun r _ => hK.integrable_mul (hm r)).symm
  have h2 : tensorSq x y = ‖hT.toLp _‖ ^ 2 := by
    rw [norm_toLp_sq]
    have : ∀ z : α × α, (∑ r, x r z.1 * y r z.2) ^ 2 =
        ∑ r, ∑ s, (x r z.1 * x s z.1) * (y r z.2 * y s z.2) := fun z => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp only [this]
    have hint : ∀ r s, Integrable (fun z : α × α => (x r z.1 * x s z.1) * (y r z.2 * y s z.2))
        (μ.prod μ) := fun r s =>
      ((Lp.memLp (x r)).integrable_mul (Lp.memLp (x s))).mul_prod
        ((Lp.memLp (y r)).integrable_mul (Lp.memLp (y s)))
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hint r s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_prod_mul (fun a => x r a * x s a) fun a => y r a * y s a, L2.inner_def, L2.inner_def]
    simp [mul_comm]
  rw [h1, h2, ← norm_toLp_sq hK, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity :
    0 ≤ ‖hK.toLp K‖ * ‖hT.toLp _‖)]
  exact abs_real_inner_le_norm _ _

end Kernel

end Bost.An

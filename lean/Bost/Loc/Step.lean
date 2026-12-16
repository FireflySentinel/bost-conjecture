import Bost.Loc.Label

/-!
# The localised Bott element: algebra at one parameter

For a matrix `B` over `ℓ¹(G;𝕜)` the matrix `clB B y y'` is the clutching idempotent of `1 + B ⊗ y` and
`1 + B ⊗ y'`. It is a product of nine factors `1 ⊗ s + B ⊗ s'`. We record norm estimates, the
propagation of such products and their locality.
-/

open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Bost

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Norms -/

theorem norm_matrix_one_le : ‖(1 : Matrix ι ι (Ell1 G 𝕜))‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, norm_one]
  · intro j _ hj; rw [Matrix.one_apply_ne hj.symm, norm_zero]
  · simp

theorem norm_skron_le (p : Matrix ι ι (Ell1 G 𝕜)) (e : Matrix κ κ 𝕜) :
    ‖skron p e‖ ≤ ‖p‖ * ‖e‖ := by
  refine Ell1.matrix_norm_le (by positivity) fun x => ?_
  calc ∑ y, ‖skron p e x y‖ = (∑ j, ‖p x.1 j‖) * ∑ b, ‖e x.2 b‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        rw [skron_apply, norm_smul, mul_comm]
    _ ≤ ‖p‖ * ‖e‖ := mul_le_mul (Ell1.matrix_row_sum_le p x.1) (Ell1.matrix_row_sum_le e x.2)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem skron_add_right (p : Matrix ι ι (Ell1 G 𝕜)) (e e' : Matrix κ κ 𝕜) :
    skron p (e + e') = skron p e + skron p e' := by
  apply Matrix.ext; intro x y; simp [skron_apply, add_smul]

theorem skron_smul_left (c : 𝕜) (p : Matrix ι ι (Ell1 G 𝕜)) (e : Matrix κ κ 𝕜) :
    skron (c • p) e = skron p (c • e) := by
  apply Matrix.ext; intro x y
  simp only [skron_apply, Matrix.smul_apply, smul_smul, smul_eq_mul, mul_comm c]

theorem skron_one_one : skron (1 : Matrix ι ι (Ell1 G 𝕜)) (1 : Matrix κ κ 𝕜) = 1 := by
  apply Matrix.ext; intro x y
  rw [skron_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]

/-- Multiplication of the rows by a real function. -/
def dmul (χ : ι → ℝ) (q : Matrix ι ι (Ell1 G 𝕜)) : Matrix ι ι (Ell1 G 𝕜) :=
  fun i j => ((χ i : ℝ) : 𝕜) • q i j

theorem dmul_sub (χ : ι → ℝ) (q q' : Matrix ι ι (Ell1 G 𝕜)) :
    dmul χ q - dmul χ q' = dmul χ (q - q') := by
  apply Matrix.ext; intro i j; simp [dmul, smul_sub]

theorem dmul_const (h : ℝ) (q : Matrix ι ι (Ell1 G 𝕜)) :
    dmul (fun _ => h) q = ((h : ℝ) : 𝕜) • q := rfl

theorem norm_dmul_le {χ : ι → ℝ} (h0 : ∀ i, 0 ≤ χ i) (h1 : ∀ i, χ i ≤ 1)
    (q : Matrix ι ι (Ell1 G 𝕜)) : ‖dmul χ q‖ ≤ ‖q‖ := by
  refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (Ell1.matrix_row_sum_le q i)
  rw [dmul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h0 i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 i)

/-! ### Products of factors -/

/-- The factor `1 ⊗ s + B ⊗ s'`. -/
def fac (B : Matrix ι ι (Ell1 G 𝕜)) (s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜) :
    Matrix (ι × κ) (ι × κ) (Ell1 G 𝕜) := skron 1 s.1 + skron B s.2

/-- The product of the factors of a list. -/
def prodF (B : Matrix ι ι (Ell1 G 𝕜)) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) :
    Matrix (ι × κ) (ι × κ) (Ell1 G 𝕜) := (l.map (fac B)).prod

@[simp] theorem prodF_nil (B : Matrix ι ι (Ell1 G 𝕜)) :
    prodF B ([] : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) = 1 := rfl

@[simp] theorem prodF_cons (B : Matrix ι ι (Ell1 G 𝕜)) (s) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) :
    prodF B (s :: l) = fac B s * prodF B l := by simp [prodF]

theorem norm_fac_le {B : Matrix ι ι (Ell1 G 𝕜)} {s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜} {c Λ : ℝ}
    (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hB : ‖B‖ ≤ Λ) (hs : ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c) :
    ‖fac B s‖ ≤ 2 * c * Λ := by
  refine (norm_add_le _ _).trans ?_
  have h1 := (norm_skron_le (1 : Matrix ι ι (Ell1 G 𝕜)) s.1).trans
    (mul_le_mul norm_matrix_one_le hs.1 (norm_nonneg _) zero_le_one)
  have h2 := (norm_skron_le B s.2).trans (mul_le_mul hB hs.2 (norm_nonneg _) (by linarith))
  nlinarith

theorem norm_prodF_le {B : Matrix ι ι (Ell1 G 𝕜)} {c Λ : ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hB : ‖B‖ ≤ Λ) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜))
    (hl : ∀ s ∈ l, ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c) : ‖prodF B l‖ ≤ (2 * c * Λ) ^ l.length := by
  induction l with
  | nil => simpa using norm_matrix_one_le
  | cons s l ih =>
    rw [prodF_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_fac_le hc hΛ hB (hl s (by simp)))
      (ih fun s hs => hl s (by simp [hs])) (norm_nonneg _) (by positivity))

theorem fac_sub (B B' : Matrix ι ι (Ell1 G 𝕜)) (s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜) :
    fac B s - fac B' s = skron (B - B') s.2 := by
  rw [fac, fac, skron_sub]; abel

theorem norm_prodF_sub_le {B B' : Matrix ι ι (Ell1 G 𝕜)} {c Λ : ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hB : ‖B‖ ≤ Λ) (hB' : ‖B'‖ ≤ Λ) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜))
    (hl : ∀ s ∈ l, ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c) :
    ‖prodF B l - prodF B' l‖ ≤ l.length * (2 * c * Λ) ^ l.length * ‖B - B'‖ := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have h1 : prodF B (s :: l) - prodF B' (s :: l) =
        (fac B s - fac B' s) * prodF B l + fac B' s * (prodF B l - prodF B' l) := by
      rw [prodF_cons, prodF_cons]; noncomm_ring
    have hl' : ∀ s ∈ l, ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c := fun s hs => hl s (by simp [hs])
    have hs := hl s (by simp)
    have h2 : ‖fac B s - fac B' s‖ ≤ 2 * c * Λ * ‖B - B'‖ := by
      rw [fac_sub]
      refine (norm_skron_le _ _).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (hs.2.trans ?_) (norm_nonneg _)
      nlinarith
    rw [h1, List.length_cons, pow_succ']
    refine (norm_add_le _ _).trans ?_
    have h3 := (norm_mul_le (fac B s - fac B' s) (prodF B l)).trans
      (mul_le_mul h2 (norm_prodF_le hc hΛ hB l hl') (norm_nonneg _) (by positivity))
    have h4 := (norm_mul_le (fac B' s) (prodF B l - prodF B' l)).trans
      (mul_le_mul (norm_fac_le hc hΛ hB' hs) (ih hl') (norm_nonneg _) (by positivity))
    push_cast
    linarith

/-- On an idempotent `q`, a product of factors is a sum of two tensor products. -/
theorem prodF_smul_idem {q : Matrix ι ι (Ell1 G 𝕜)} (hq : q * q = q) (h : 𝕜)
    (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) :
    prodF (h • q) l = skron q (l.map fun s => s.1 + h • s.2).prod +
      skron (1 - q) (l.map fun s => s.1).prod := by
  have h1 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have h2 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  have h3 : (1 - q) * (1 - q) = 1 - q := by rw [mul_sub, mul_one, h2, sub_zero]
  induction l with
  | nil =>
    simp only [prodF_nil, List.map_nil, List.prod_nil]
    rw [← skron_add, add_sub_cancel, skron_one_one]
  | cons s l ih =>
    have h4 : fac (h • q) s = skron q (s.1 + h • s.2) + skron (1 - q) s.1 := by
      rw [fac, skron_smul_left, skron_add_right, skron_sub]; abel
    rw [prodF_cons, ih, h4, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    simp only [mul_add, add_mul, skron_mul, hq, h1, h2, h3, skron_zero, add_zero, zero_add]

/-! ### Supports -/

/-- The support of a matrix over `ℓ¹(G;𝕜)` is contained in a relation. -/
def Supp (R : ι → G → ι → Prop) (A : Matrix ι ι (Ell1 G 𝕜)) : Prop :=
  ∀ i j g, A i j g ≠ 0 → R i g j

theorem matrix_mul_path {A B : Matrix ι ι (Ell1 G 𝕜)} {i k : ι} {g : G} (h : (A * B) i k g ≠ 0) :
    ∃ j h₁ h₂, A i j h₁ ≠ 0 ∧ B j k h₂ ≠ 0 ∧ h₁ * h₂ = g := by
  rw [Matrix.mul_apply, Ell1.coe_sum] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Ell1.mul_apply] at hj
  have : ∃ h₁, A i j h₁ * B j k (h₁⁻¹ * g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hj (by simp [hcon])
  obtain ⟨h₁, hh⟩ := this
  exact ⟨j, h₁, h₁⁻¹ * g, left_ne_zero_of_mul hh, right_ne_zero_of_mul hh, by group⟩

theorem one_path {i j : ι} {g : G} (h : (1 : Matrix ι ι (Ell1 G 𝕜)) i j g ≠ 0) : i = j ∧ g = 1 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Ell1.one_apply] at h
    exact ⟨rfl, by by_contra hg; exact h (ite_eq_right hg)⟩
  · rw [Matrix.one_apply_ne hij] at h
    exact absurd rfl h

theorem add_path {A B : Matrix ι ι (Ell1 G 𝕜)} {i j : ι} {g : G} (h : (A + B) i j g ≠ 0) :
    A i j g ≠ 0 ∨ B i j g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h (by rw [Matrix.add_apply, Ell1.add_apply, hcon.1, hcon.2, add_zero])

theorem skron_path {A : Matrix ι ι (Ell1 G 𝕜)} {e : Matrix κ κ 𝕜} {x y : ι × κ} {g : G}
    (h : skron A e x y g ≠ 0) : A x.1 y.1 g ≠ 0 := by
  intro h0
  exact h (by rw [skron_apply, Ell1.smul_apply, h0, smul_zero])

/-- A family of relations indexed by a length. -/
structure RelF (R : ℝ → ι → G → ι → Prop) : Prop where
  refl : ∀ e i, 0 ≤ e → R e i 1 i
  comp : ∀ e e' i j k g h, 0 ≤ e → 0 ≤ e' → R e i g j → R e' j h k → R (e + e') i (g * h) k

theorem RelF.mono {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e e' : ℝ} (he : 0 ≤ e) (hee : e ≤ e')
    {i j : ι} {g : G} (h : R e i g j) : R e' i g j := by
  have := hR.comp e (e' - e) i j j g 1 he (by linarith) h (hR.refl _ _ (by linarith))
  rwa [mul_one, add_sub_cancel] at this

theorem fac_path {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {B : Matrix ι ι (Ell1 G 𝕜)} (hB : Supp (R e) B) {s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜} {x y : ι × κ}
    {g : G} (h : fac B s x y g ≠ 0) : R e x.1 g y.1 := by
  rcases add_path h with h | h
  · obtain ⟨h1, rfl⟩ := one_path (skron_path h)
    rw [← h1]; exact hR.refl _ _ he
  · exact hB _ _ _ (skron_path h)

theorem prodF_path {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {B : Matrix ι ι (Ell1 G 𝕜)} (hB : Supp (R e) B) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜))
    {x y : ι × κ} {g : G} (h : prodF B l x y g ≠ 0) : R (l.length * e) x.1 g y.1 := by
  induction l generalizing x y g with
  | nil =>
    obtain ⟨rfl, rfl⟩ := one_path h
    exact hR.refl _ _ (by simp)
  | cons s l ih =>
    rw [prodF_cons] at h
    obtain ⟨z, h₁, h₂, h3, h4, rfl⟩ := matrix_mul_path h
    have := hR.comp _ _ _ _ _ _ _ he (by positivity) (fac_path hR he hB h3) (ih h4)
    rw [List.length_cons]; push_cast
    rwa [add_mul, one_mul, add_comm]

theorem Supp.dmul {R : ι → G → ι → Prop} {q : Matrix ι ι (Ell1 G 𝕜)} (hq : Supp R q) (χ : ι → ℝ) :
    Supp R (Bost.dmul χ q) := fun i j g h => hq i j g fun h0 => h (by
      rw [Bost.dmul, Ell1.smul_apply, h0, smul_zero])

theorem Supp.smul {R : ι → G → ι → Prop} {q : Matrix ι ι (Ell1 G 𝕜)} (hq : Supp R q) (c : 𝕜) :
    Supp R (c • q) := fun i j g h => hq i j g fun h0 => h (by
      rw [Matrix.smul_apply, Ell1.smul_apply, h0, smul_zero])

/-- Locality: a row of a product of factors depends on the cut-off only near the row. -/
theorem prodF_row_congr {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {q : Matrix ι ι (Ell1 G 𝕜)} (hq : Supp (R e) q) {χ : ι → ℝ} {c : ℝ} (x : ι × κ)
    (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) (a : ℝ) (ha : 0 ≤ a)
    (u : Matrix (ι × κ) (ι × κ) (Ell1 G 𝕜)) (hu : ∀ y g, u x y g ≠ 0 → R a x.1 g y.1)
    (hχ : ∀ g j, R (a + l.length * e) x.1 g j → χ j = c) :
    (u * prodF (dmul χ q) l) x = (u * prodF ((c : 𝕜) • q) l) x := by
  induction l generalizing a u with
  | nil => rfl
  | cons s l ih =>
    have hlen : 0 ≤ (l.length : ℝ) * e := by positivity
    have h1 : (u * fac (dmul χ q) s) x = (u * fac ((c : 𝕜) • q) s) x := by
      funext y
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : u x z = 0
      · rw [hz, zero_mul, zero_mul]
      · obtain ⟨g, hg⟩ : ∃ g, u x z g ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hz (Ell1.ext fun g => hcon g)
        have h2 : χ z.1 = c := hχ g z.1 (hR.mono ha (by
          rw [List.length_cons]; push_cast; nlinarith) (hu z g hg))
        congr 1
        simp only [fac, Matrix.add_apply, skron_apply, dmul, Matrix.smul_apply, h2]
    have h3 : ∀ v : Matrix (ι × κ) (ι × κ) (Ell1 G 𝕜),
        (u * fac (dmul χ q) s * v) x = (u * fac ((c : 𝕜) • q) s * v) x := by
      intro v
      funext y
      rw [Matrix.mul_apply, Matrix.mul_apply, h1]
    rw [prodF_cons, prodF_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
    refine ih (a + e) (by linarith) _ ?_ ?_
    · intro y g hg
      obtain ⟨z, h₁, h₂, h4, h5, rfl⟩ := matrix_mul_path hg
      exact hR.comp _ _ _ _ _ _ _ ha he (hu _ _ h4) (fac_path hR he (hq.smul _) h5)
    · intro g j hg
      refine hχ g j ?_
      rw [List.length_cons]; push_cast
      convert hg using 1
      ring

/-! ### The clutching matrix -/

section Clutching
variable {c : ℕ}

/-- Flattening of a two by two matrix of scalar matrices. -/
abbrev cp (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) 𝕜)) :
    Matrix (Fin 2 × Fin c) (Fin 2 × Fin c) 𝕜 := Matrix.comp _ _ _ _ _ M

/-- The nine factors of the clutching idempotent. -/
def clList (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    List (Matrix (Fin 2 × Fin c) (Fin 2 × Fin c) 𝕜 × Matrix (Fin 2 × Fin c) (Fin 2 × Fin c) 𝕜) :=
  [(cp !![1, 1; 0, 1], cp !![0, y; 0, 0]), (cp !![1, 0; -1, 1], cp !![0, 0; -y', 0]),
    (cp !![1, 1; 0, 1], cp !![0, y; 0, 0]), (cp !![0, -1; 1, 0], cp 0), (cp !![1, 0; 0, 0], cp 0),
    (cp !![0, 1; -1, 0], cp 0), (cp !![1, -1; 0, 1], cp !![0, -y; 0, 0]),
    (cp !![1, 0; 1, 1], cp !![0, 0; y', 0]), (cp !![1, -1; 0, 1], cp !![0, -y; 0, 0])]

theorem length_clList (y y' : Matrix (Fin c) (Fin c) 𝕜) : (clList y y').length = 9 := rfl

/-- The clutching idempotent of `1 + B ⊗ y` and `1 + B ⊗ y'`. -/
def clB (B : Matrix ι ι (Ell1 G 𝕜)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G 𝕜) := prodF B (clList y y')

/-- Rearrangement of indices, as a monoid homomorphism. -/
def psi : Matrix (Fin 2) (Fin 2) (Matrix (ι × Fin c) (ι × Fin c) (Ell1 G 𝕜)) →*
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G 𝕜) where
  toFun M := Matrix.of fun x y => M x.2.1 y.2.1 (x.1, x.2.2) (y.1, y.2.2)
  map_one' := by
    apply Matrix.ext; intro x y
    obtain ⟨i, a, b⟩ := x
    obtain ⟨j, a', b'⟩ := y
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : i = j <;> by_cases h3 : b = b' <;>
      simp [h1, h2, h3, Matrix.one_apply]
  map_mul' M N := by
    apply Matrix.ext; intro x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]

theorem psi_fac (B : Matrix ι ι (Ell1 G 𝕜)) (M M' : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) 𝕜)) :
    fac B (cp M, cp M') = psi (Matrix.of fun i j => skron 1 (M i j) + skron B (M' i j)) := rfl

set_option maxHeartbeats 0 in
theorem clB_eq_psi (B : Matrix ι ι (Ell1 G 𝕜)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB B y y' = psi (clutch (1 + skron B y) (1 + skron B y')) := by
  have hz : skron B (0 : Matrix (Fin c) (Fin c) 𝕜) = 0 := by
    apply Matrix.ext; intro x y; simp [skron_apply]
  have hz1 : skron (1 : Matrix ι ι (Ell1 G 𝕜)) (0 : Matrix (Fin c) (Fin c) 𝕜) = 0 := by
    apply Matrix.ext; intro x y; simp [skron_apply]
  have hn : ∀ (A : Matrix ι ι (Ell1 G 𝕜)) (e : Matrix (Fin c) (Fin c) 𝕜),
      skron A (-e) = -skron A e := fun A e => by
    apply Matrix.ext; intro x y; simp [skron_apply]
  simp only [clB, clList, prodF_cons, prodF_nil, mul_one, psi_fac, ← map_mul (psi (ι := ι) (G := G) (𝕜 := 𝕜) (c := c)), clutch, wMat, wInv]
  congr 1
  simp only [Matrix.mul_assoc]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, skron_one_one]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, hn, skron_one_one, add_comm]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, skron_one_one]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, hn, skron_one_one]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, skron_one_one]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, hn, skron_one_one]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, hn, skron_one_one, add_comm]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, skron_one_one]
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hz, hz1, hn, skron_one_one, add_comm]

theorem clB_idem (B : Matrix ι ι (Ell1 G 𝕜)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB B y y' * clB B y y' = clB B y y' := by
  rw [clB_eq_psi, ← map_mul, clutch_idem]

theorem prod_clList (h : 𝕜) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    ((clList y y').map fun s => s.1 + h • s.2).prod = cp (clutch (1 + h • y) (1 + h • y')) := by
  have key : ∀ M M' : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) 𝕜),
      cp M + h • cp M' = Matrix.compRingEquiv (Fin 2) (Fin c) 𝕜 (M + h • M') := fun _ _ => rfl
  change _ = Matrix.compRingEquiv (Fin 2) (Fin c) 𝕜 _
  simp only [clList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, key,
    ← map_mul, clutch, wMat, wInv]
  congr 1
  simp only [Matrix.mul_assoc]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  congr 1
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem prod_clList_fst (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    ((clList y y').map fun s => s.1).prod = cp !![1, 0; 0, 0] := by
  have h := prod_clList (0 : 𝕜) y y'
  simpa [clutch_one_one] using h

/-- For a constant cut-off and an idempotent `q` the clutching matrix is the Bott product. -/
theorem clB_smul {q : Matrix ι ι (Ell1 G 𝕜)} (hq : q * q = q) (h : 𝕜)
    (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB (h • q) y y' = skron q (cp (clutch (1 + h • y) (1 + h • y'))) +
      skron (1 - q) (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) := by
  rw [clB, prodF_smul_idem hq, prod_clList, prod_clList_fst]

/-- If the cut-off is constantly `0` or `1`, the clutching matrix is constant. -/
theorem clB_const {q : Matrix ι ι (Ell1 G 𝕜)} (hq : q * q = q) {h : ℝ} (hh : h = 0 ∨ h = 1)
    {y y' : Matrix (Fin c) (Fin c) 𝕜} (h1 : (1 + y) * (1 + y') = 1) (h2 : (1 + y') * (1 + y) = 1) :
    clB ((h : 𝕜) • q) y y' = skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) := by
  have h3 : clutch (1 + (h : 𝕜) • y) (1 + (h : 𝕜) • y') = !![1, 0; 0, 0] := by
    rcases hh with rfl | rfl
    · simpa using clutch_one_one
    · simpa using clutch_inv h1 h2
  rw [clB_smul hq, h3, ← skron_add, add_sub_cancel]

theorem clB_zero (B : Matrix ι ι (Ell1 G 𝕜)) :
    clB B (0 : Matrix (Fin c) (Fin c) 𝕜) 0 = skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) := by
  have h1 : ∀ s ∈ clList (0 : Matrix (Fin c) (Fin c) 𝕜) 0, fac B s = fac 0 s := by
    intro s hs
    have : s.2 = 0 := by
      have h0 : cp (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) 𝕜)) = 0 := by
        apply Matrix.ext; intro i j
        obtain ⟨i, a⟩ := i
        obtain ⟨j, b⟩ := j
        fin_cases i <;> fin_cases j <;> rfl
      simp only [clList, neg_zero, h0, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [fac, fac, this]
    congr 1
    apply Matrix.ext; intro x y; simp [skron_apply]
  have h2 : clB B (0 : Matrix (Fin c) (Fin c) 𝕜) 0 = clB ((0 : 𝕜) • (0 : Matrix ι ι (Ell1 G 𝕜))) 0 0 := by
    rw [clB, clB, prodF, prodF, smul_zero, List.map_congr_left h1]
  rw [h2, clB_smul (by simp)]
  simp

/-! ### One localisation step -/

/-- The estimate of one localisation step at one parameter. -/
theorem near_clB {R : ℝ → ι → G → ι → Prop} (hR : RelF R) (test : ι → Prop) {χ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ χ i) (h1 : ∀ i, χ i ≤ 1) {e δ C Λ : ℝ} (he : 0 ≤ e) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ)
    (hχ : ∀ i, ¬ test i → (χ i = 0 ∨ χ i = 1) ∧ ∀ g j, R (9 * e) i g j → χ j = χ i)
    {q q' : Matrix ι ι (Ell1 G 𝕜)} (hq : q * q = q) (hqΛ : ‖q‖ ≤ Λ) (hqΛ' : ‖q'‖ ≤ Λ)
    (hqq : ‖q - q'‖ ≤ δ) (hs : Supp (R e) q') {y y' : Matrix (Fin c) (Fin c) 𝕜}
    (hy1 : (1 + y) * (1 + y') = 1) (hy2 : (1 + y') * (1 + y) = 1)
    (hl : ∀ s ∈ clList y y', ‖s.1‖ ≤ C ∧ ‖s.2‖ ≤ C) :
    ∃ P, ‖clB (dmul χ q) y y' - P‖ ≤ 18 * (2 * C * Λ) ^ 9 * δ ∧
      ∀ x x' g, P x x' g ≠ 0 → (x.1 = x'.1 ∧ g = 1) ∨ (test x.1 ∧ R (9 * e) x.1 g x'.1) := by
  classical
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hqq
  have hlip : ∀ B B' : Matrix ι ι (Ell1 G 𝕜), ‖B‖ ≤ Λ → ‖B'‖ ≤ Λ → ‖B - B'‖ ≤ δ →
      ‖clB B y y' - clB B' y y'‖ ≤ 9 * (2 * C * Λ) ^ 9 * δ := by
    intro B B' hB hB' hBB
    have := norm_prodF_sub_le hC hΛ hB hB' (clList y y') hl
    rw [length_clList] at this
    refine this.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hBB (by positivity)
  have hA := hlip (dmul χ q) (dmul χ q') ((norm_dmul_le h0 h1 q).trans hqΛ)
    ((norm_dmul_le h0 h1 q').trans hqΛ') (by rw [dmul_sub]; exact (norm_dmul_le h0 h1 _).trans hqq)
  let P : Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G 𝕜) := fun x => if test x.1 then clB (dmul χ q') y y' x else
    skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) x
  refine ⟨P, ?_, ?_⟩
  · refine Ell1.matrix_norm_le (by positivity) fun x => ?_
    by_cases hx : test x.1
    · have h2 : ∀ z, (clB (dmul χ q) y y' - P) x z = (clB (dmul χ q) y y' - clB (dmul χ q') y y') x z := by
        intro z; rw [Matrix.sub_apply, Matrix.sub_apply]; simp only [P, ite_eq_left hx]
      simp only [h2]
      refine (Ell1.matrix_row_sum_le _ x).trans (hA.trans ?_)
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * C * Λ) ^ 9) hδ]
    · obtain ⟨h3, h4⟩ := hχ x.1 hx
      have h5 : clB (dmul χ q') y y' x = clB ((χ x.1 : 𝕜) • q') y y' x := by
        have := prodF_row_congr hR he hs (χ := χ) (c := χ x.1) x (clList y y') 0 le_rfl 1
          (fun y g hg => by
            obtain ⟨rfl, rfl⟩ := one_path hg
            exact hR.refl _ _ le_rfl)
          (fun g j hg => h4 g j (by rw [length_clList] at hg; push_cast at hg; rwa [zero_add] at hg))
        rwa [one_mul, one_mul] at this
      have hn : ∀ B : Matrix ι ι (Ell1 G 𝕜), ‖(χ x.1 : 𝕜) • B‖ ≤ ‖B‖ := fun B => by
        rw [← dmul_const]; exact norm_dmul_le (fun _ => h0 _) (fun _ => h1 _) B
      have hB := hlip ((χ x.1 : 𝕜) • q') ((χ x.1 : 𝕜) • q) ((hn _).trans hqΛ') ((hn _).trans hqΛ)
        (by rw [← smul_sub]; exact (hn _).trans (by rw [norm_sub_rev]; exact hqq))
      have h2 : ∀ z, (clB (dmul χ q) y y' - P) x z = (clB (dmul χ q) y y' - clB (dmul χ q') y y') x z +
            (clB ((χ x.1 : 𝕜) • q') y y' - clB ((χ x.1 : 𝕜) • q) y y') x z := by
        intro z
        rw [clB_const hq h3 hy1 hy2, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply]; simp only [P, ite_eq_right hx, h5]
        abel
      simp only [h2]
      calc ∑ z, ‖(clB (dmul χ q) y y' - clB (dmul χ q') y y') x z +
            (clB ((χ x.1 : 𝕜) • q') y y' - clB ((χ x.1 : 𝕜) • q) y y') x z‖
          ≤ ∑ z, (‖(clB (dmul χ q) y y' - clB (dmul χ q') y y') x z‖ +
            ‖(clB ((χ x.1 : 𝕜) • q') y y' - clB ((χ x.1 : 𝕜) • q) y y') x z‖) :=
            Finset.sum_le_sum fun _ _ => norm_add_le _ _
        _ ≤ _ := by
            rw [Finset.sum_add_distrib]
            have h6 := (Ell1.matrix_row_sum_le _ x).trans hA
            have h7 := (Ell1.matrix_row_sum_le _ x).trans hB
            linarith
  · intro x x' g hg
    by_cases hx : test x.1
    · simp only [P, ite_eq_left hx] at hg
      refine Or.inr ⟨hx, ?_⟩
      have := prodF_path hR he (hs.dmul χ) (clList y y') hg
      rwa [length_clList] at this
    · simp only [P, ite_eq_right hx] at hg
      obtain ⟨h3, h4⟩ := one_path (skron_path hg)
      exact Or.inl ⟨h3, h4⟩

end Clutching

end Bost

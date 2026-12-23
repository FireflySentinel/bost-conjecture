module

public import Bost.Loc.Bott

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section


namespace Bost.GradedLoc

variable {𝕜 : Type*} [RCLike 𝕜] {G R₀ : Type*} [Group G]
  [NormedRing R₀] [NormedAlgebra 𝕜 R₀] [CompleteSpace R₀] [NormOneClass R₀]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem norm_matrix_one_le : ‖(1 : Matrix ι ι (Ell1 G R₀))‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, norm_one]
  · intro j _ hj; rw [Matrix.one_apply_ne hj.symm, norm_zero]
  · simp

omit [NormOneClass R₀] in
theorem norm_skron_le (p : Matrix ι ι (Ell1 G R₀)) (e : Matrix κ κ 𝕜) :
    ‖skron p e‖ ≤ ‖p‖ * ‖e‖ := by
  refine Ell1.matrix_norm_le (by positivity) fun x => ?_
  calc ∑ y, ‖skron p e x y‖ = (∑ j, ‖p x.1 j‖) * ∑ b, ‖e x.2 b‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        rw [skron_apply, norm_smul, mul_comm]
    _ ≤ ‖p‖ * ‖e‖ := mul_le_mul (Ell1.matrix_row_sum_le p x.1) (Ell1.matrix_row_sum_le e x.2)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_add_right (p : Matrix ι ι (Ell1 G R₀)) (e e' : Matrix κ κ 𝕜) :
    skron p (e + e') = skron p e + skron p e' := by
  apply Matrix.ext; intro x y; simp [skron_apply, add_smul]

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_smul_left (c : 𝕜) (p : Matrix ι ι (Ell1 G R₀)) (e : Matrix κ κ 𝕜) :
    skron (c • p) e = skron p (c • e) := by
  apply Matrix.ext; intro x y
  simp only [skron_apply, Matrix.smul_apply, smul_smul, smul_eq_mul, mul_comm c]

omit [NormOneClass R₀] [Fintype ι] [Fintype κ] in
theorem skron_one_one : skron (1 : Matrix ι ι (Ell1 G R₀)) (1 : Matrix κ κ 𝕜) = 1 := by
  apply Matrix.ext; intro x y
  rw [skron_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]

def dmul (χ : ι → ℝ) (q : Matrix ι ι (Ell1 G R₀)) : Matrix ι ι (Ell1 G R₀) :=
  fun i j => ((χ i : ℝ) : 𝕜) • q i j

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] in
theorem dmul_sub (χ : ι → ℝ) (q q' : Matrix ι ι (Ell1 G R₀)) :
    dmul (𝕜 := 𝕜) χ q - dmul (𝕜 := 𝕜) χ q' = dmul (𝕜 := 𝕜) χ (q - q') := by
  apply Matrix.ext; intro i j; simp [dmul, smul_sub]

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] in
theorem dmul_const (h : ℝ) (q : Matrix ι ι (Ell1 G R₀)) :
    dmul (𝕜 := 𝕜) (fun _ => h) q = ((h : ℝ) : 𝕜) • q := rfl

omit [NormOneClass R₀] in
theorem norm_dmul_le {χ : ι → ℝ} (h0 : ∀ i, 0 ≤ χ i) (h1 : ∀ i, χ i ≤ 1)
    (q : Matrix ι ι (Ell1 G R₀)) : ‖dmul (𝕜 := 𝕜) χ q‖ ≤ ‖q‖ := by
  refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (Ell1.matrix_row_sum_le q i)
  rw [dmul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h0 i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 i)

def fac (B : Matrix ι ι (Ell1 G R₀)) (s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜) :
    Matrix (ι × κ) (ι × κ) (Ell1 G R₀) := skron 1 s.1 + skron B s.2

def prodF (B : Matrix ι ι (Ell1 G R₀)) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) :
    Matrix (ι × κ) (ι × κ) (Ell1 G R₀) := (l.map (fac B)).prod

omit [NormOneClass R₀] in
@[simp] theorem prodF_nil (B : Matrix ι ι (Ell1 G R₀)) :
    prodF B ([] : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) = 1 := rfl

omit [NormOneClass R₀] in
@[simp] theorem prodF_cons (B : Matrix ι ι (Ell1 G R₀)) (s) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) :
    prodF B (s :: l) = fac B s * prodF B l := by simp [prodF]

theorem norm_fac_le {B : Matrix ι ι (Ell1 G R₀)} {s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜} {c Λ : ℝ}
    (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hB : ‖B‖ ≤ Λ) (hs : ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c) :
    ‖fac B s‖ ≤ 2 * c * Λ := by
  refine (norm_add_le _ _).trans ?_
  have h1 := (norm_skron_le (1 : Matrix ι ι (Ell1 G R₀)) s.1).trans
    (mul_le_mul norm_matrix_one_le hs.1 (norm_nonneg _) zero_le_one)
  have h2 := (norm_skron_le B s.2).trans (mul_le_mul hB hs.2 (norm_nonneg _) (by linarith))
  nlinarith

theorem norm_prodF_le {B : Matrix ι ι (Ell1 G R₀)} {c Λ : ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hB : ‖B‖ ≤ Λ) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜))
    (hl : ∀ s ∈ l, ‖s.1‖ ≤ c ∧ ‖s.2‖ ≤ c) : ‖prodF B l‖ ≤ (2 * c * Λ) ^ l.length := by
  induction l with
  | nil => simpa using norm_matrix_one_le
  | cons s l ih =>
    rw [prodF_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_fac_le hc hΛ hB (hl s (by simp)))
      (ih fun s hs => hl s (by simp [hs])) (norm_nonneg _) (by positivity))

omit [NormOneClass R₀] [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem fac_sub (B B' : Matrix ι ι (Ell1 G R₀)) (s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜) :
    fac B s - fac B' s = skron (B - B') s.2 := by
  rw [fac, fac, skron_sub]; abel

theorem norm_prodF_sub_le {B B' : Matrix ι ι (Ell1 G R₀)} {c Λ : ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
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

omit [NormOneClass R₀] in
theorem prodF_smul_idem {q : Matrix ι ι (Ell1 G R₀)} (hq : q * q = q) (h : 𝕜)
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

def Supp (R : ι → G → ι → Prop) (A : Matrix ι ι (Ell1 G R₀)) : Prop :=
  ∀ i j g, A i j g ≠ 0 → R i g j

omit [NormOneClass R₀] [DecidableEq ι] in
theorem matrix_mul_path {A B : Matrix ι ι (Ell1 G R₀)} {i k : ι} {g : G} (h : (A * B) i k g ≠ 0) :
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

omit [NormOneClass R₀] [Fintype ι] in
theorem one_path {i j : ι} {g : G} (h : (1 : Matrix ι ι (Ell1 G R₀)) i j g ≠ 0) : i = j ∧ g = 1 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Ell1.one_apply] at h
    exact ⟨rfl, by by_contra hg; exact h (ite_eq_right hg)⟩
  · rw [Matrix.one_apply_ne hij] at h
    exact absurd rfl h

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] in
theorem add_path {A B : Matrix ι ι (Ell1 G R₀)} {i j : ι} {g : G} (h : (A + B) i j g ≠ 0) :
    A i j g ≠ 0 ∨ B i j g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h (by rw [Matrix.add_apply, Ell1.add_apply, hcon.1, hcon.2, add_zero])

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_path {A : Matrix ι ι (Ell1 G R₀)} {e : Matrix κ κ 𝕜} {x y : ι × κ} {g : G}
    (h : skron A e x y g ≠ 0) : A x.1 y.1 g ≠ 0 := by
  intro h0
  exact h (by rw [skron_apply, Ell1.smul_apply, h0, smul_zero])

omit [NormOneClass R₀] [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem fac_path {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {B : Matrix ι ι (Ell1 G R₀)} (hB : Supp (R e) B) {s : Matrix κ κ 𝕜 × Matrix κ κ 𝕜} {x y : ι × κ}
    {g : G} (h : fac B s x y g ≠ 0) : R e x.1 g y.1 := by
  rcases add_path h with h | h
  · obtain ⟨h1, rfl⟩ := one_path (skron_path h)
    rw [← h1]; exact hR.refl _ _ he
  · exact hB _ _ _ (skron_path h)

omit [NormOneClass R₀] in
theorem prodF_path {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {B : Matrix ι ι (Ell1 G R₀)} (hB : Supp (R e) B) (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜))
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

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] in
theorem Supp.dmul {R : ι → G → ι → Prop} {q : Matrix ι ι (Ell1 G R₀)} (hq : Supp R q) (χ : ι → ℝ) :
    Supp R (dmul (𝕜 := 𝕜) χ q) := fun i j g h => hq i j g fun h0 => h (by
      rw [GradedLoc.dmul, Ell1.smul_apply, h0, smul_zero])

omit [NormOneClass R₀] [Fintype ι] [DecidableEq ι] in
theorem Supp.smul {R : ι → G → ι → Prop} {q : Matrix ι ι (Ell1 G R₀)} (hq : Supp R q) (c : 𝕜) :
    Supp R (c • q) := fun i j g h => hq i j g fun h0 => h (by
      rw [Matrix.smul_apply, Ell1.smul_apply, h0, smul_zero])

omit [NormOneClass R₀] in
theorem prodF_row_congr {R : ℝ → ι → G → ι → Prop} (hR : RelF R) {e : ℝ} (he : 0 ≤ e)
    {q : Matrix ι ι (Ell1 G R₀)} (hq : Supp (R e) q) {χ : ι → ℝ} {c : ℝ} (x : ι × κ)
    (l : List (Matrix κ κ 𝕜 × Matrix κ κ 𝕜)) (a : ℝ) (ha : 0 ≤ a)
    (u : Matrix (ι × κ) (ι × κ) (Ell1 G R₀)) (hu : ∀ y g, u x y g ≠ 0 → R a x.1 g y.1)
    (hχ : ∀ g j, R (a + l.length * e) x.1 g j → χ j = c) :
    (u * prodF (dmul (𝕜 := 𝕜) χ q) l) x = (u * prodF ((c : 𝕜) • q) l) x := by
  induction l generalizing a u with
  | nil => rfl
  | cons s l ih =>
    have hlen : 0 ≤ (l.length : ℝ) * e := by positivity
    have h1 : (u * fac (dmul (𝕜 := 𝕜) χ q) s) x = (u * fac ((c : 𝕜) • q) s) x := by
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
    have h3 : ∀ v : Matrix (ι × κ) (ι × κ) (Ell1 G R₀),
        (u * fac (dmul (𝕜 := 𝕜) χ q) s * v) x = (u * fac ((c : 𝕜) • q) s * v) x := by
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

section Clutching
variable {c : ℕ}

def clB (B : Matrix ι ι (Ell1 G R₀)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G R₀) := prodF B (clList y y')

def psi : Matrix (Fin 2) (Fin 2) (Matrix (ι × Fin c) (ι × Fin c) (Ell1 G R₀)) →*
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G R₀) where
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

omit [NormOneClass R₀] in
theorem psi_fac (B : Matrix ι ι (Ell1 G R₀)) (M M' : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) 𝕜)) :
    fac B (cp M, cp M') = psi (Matrix.of fun i j => skron 1 (M i j) + skron B (M' i j)) := rfl

omit [NormOneClass R₀] in
theorem clB_eq_psi (B : Matrix ι ι (Ell1 G R₀)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB B y y' = psi (clutch (1 + skron B y) (1 + skron B y')) := by
  refine clList_product (skron (1 : Matrix ι ι (Ell1 G R₀))) (skron B)
    skron_one_one ?_ ?_ ?_ ?_ psi (fac B) (psi_fac B) y y'
  · apply Matrix.ext
    intro x z
    simp [skron_apply]
  · rw [← skron_one_one (ι := ι) (G := G) (𝕜 := 𝕜) (R₀ := R₀) (κ := Fin c)]
    apply Matrix.ext
    intro x z
    simp [skron_apply]
  · apply Matrix.ext
    intro x z
    simp [skron_apply]
  · intro a
    apply Matrix.ext
    intro x z
    simp [skron_apply]

omit [NormOneClass R₀] in
theorem clB_idem (B : Matrix ι ι (Ell1 G R₀)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB B y y' * clB B y y' = clB B y y' := by
  rw [clB_eq_psi, ← map_mul, clutch_idem]

omit [NormOneClass R₀] in
theorem clB_smul {q : Matrix ι ι (Ell1 G R₀)} (hq : q * q = q) (h : 𝕜)
    (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB (h • q) y y' = skron q (cp (clutch (1 + h • y) (1 + h • y'))) +
      skron (1 - q) (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) := by
  rw [clB, prodF_smul_idem hq, prod_clList, prod_clList_fst]

omit [NormOneClass R₀] in
theorem clB_const {q : Matrix ι ι (Ell1 G R₀)} (hq : q * q = q) {h : ℝ} (hh : h = 0 ∨ h = 1)
    {y y' : Matrix (Fin c) (Fin c) 𝕜} (h1 : (1 + y) * (1 + y') = 1) (h2 : (1 + y') * (1 + y) = 1) :
    clB ((h : 𝕜) • q) y y' = skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0]) := by
  have h3 : clutch (1 + (h : 𝕜) • y) (1 + (h : 𝕜) • y') = !![1, 0; 0, 0] := by
    rcases hh with rfl | rfl
    · simpa using clutch_one_one
    · simpa using clutch_inv h1 h2
  rw [clB_smul hq, h3, ← skron_add, add_sub_cancel]

omit [NormOneClass R₀] in
theorem clB_zero (B : Matrix ι ι (Ell1 G R₀)) :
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
  have h2 : clB B (0 : Matrix (Fin c) (Fin c) 𝕜) 0 = clB ((0 : 𝕜) • (0 : Matrix ι ι (Ell1 G R₀))) (0 : Matrix (Fin c) (Fin c) 𝕜) 0 := by
    rw [clB, clB, prodF, prodF, smul_zero, List.map_congr_left h1]
  rw [h2, clB_smul (by simp)]
  simp

end Clutching
end Bost.GradedLoc

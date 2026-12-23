module

public import Bost.IdemFix
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open Matrix

namespace Bost.KTheory.Toeplitz


abbrev Laurent (A : Type*) [NormedRing A] := Ell1 (Multiplicative ℤ) A

variable {A : Type*} [NormedRing A]

def coeff (a : Laurent A) (k : ℤ) : A := a (Multiplicative.ofAdd k)

def radius (a : Laurent A) (r : ℕ) : Prop :=
  ∀ k : ℤ, k < -(r : ℤ) ∨ (r : ℤ) < k → coeff a k = 0

def finite (n : ℕ) (a : Laurent A) : Matrix (Fin n) (Fin n) A :=
  fun i j => coeff a ((i.val : ℤ) - (j.val : ℤ))

theorem norm_le_of_row_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ A) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) : ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hb : (Finset.univ.sup fun i : ι => ∑ j : κ, ‖M i j‖₊) ≤ C.toNNReal := by
    apply Finset.sup_le
    intro i _
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hC, NNReal.coe_sum] using h i)
  exact (NNReal.coe_le_coe.mpr hb).trans_eq (Real.coe_toNNReal _ hC)

theorem row_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ A) (i : ι) :
    ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊)
    (Finset.mem_univ i))
  simpa only [NNReal.coe_sum, coe_nnnorm] using h

theorem norm_finite_le (n : ℕ) (a : Laurent A) : ‖finite n a‖ ≤ ‖a‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  let f (j : Fin n) : Multiplicative ℤ := Multiplicative.ofAdd ((i.val : ℤ) - j.val)
  have hf : Function.Injective f := by
    intro j k e
    apply Fin.ext
    have he : (i.val : ℤ) - j.val = (i.val : ℤ) - k.val := e
    omega
  calc
    ∑ j : Fin n, ‖finite n a i j‖ = ∑ g ∈ Finset.univ.image f, ‖a g‖ := by
      rw [Finset.sum_image (fun _ _ _ _ e => hf e)]
      rfl
    _ ≤ ‖a‖ := a.sum_norm_le _

theorem finite_add (n : ℕ) (a b : Laurent A) : finite n (a+b) = finite n a + finite n b := rfl

theorem finite_sub (n : ℕ) (a b : Laurent A) : finite n (a-b) = finite n a - finite n b := rfl

theorem finite_one (n : ℕ) : finite n (1 : Laurent A) = 1 := by
  ext i j
  change coeff (1 : Laurent A) ((i.val : ℤ)-j.val) = _
  rw [coeff, Ell1.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j; simp
  · have h : Multiplicative.ofAdd ((i.val : ℤ) - j.val) ≠ 1 := by
      intro e; apply hij; apply Fin.ext
      have hh : (i.val : ℤ)-j.val = 0 := e
      omega
    rw [ite_eq_right h, ite_eq_right hij]

def separated {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j, M i j ≠ 0 →
    (i.val < r ∧ j.val < r) ∨ (n ≤ i.val + r ∧ n ≤ j.val + r)

def band {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j, M i j ≠ 0 → i.val ≤ j.val + r ∧ j.val ≤ i.val + r

theorem band_finite {a : Laurent A} {r : ℕ} (ha : radius a r) (n : ℕ) : band r (finite n a) := by
  intro i j hij
  constructor <;> by_contra hc <;> apply hij <;> apply ha <;> omega

theorem separated_mono {n r s : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (h : separated r M) (hrs : r ≤ s) : separated s M := by
  intro i j hij
  rcases h i j hij with h' | h'
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem separated_band {n r : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (h : separated r M) : band r M := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  rcases h i j hij with h'|h' <;> constructor <;> omega

theorem separated_add {n r : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) (hN : separated r N) : separated r (M + N) := by
  intro i j h
  by_cases hz : M i j = 0
  · exact hN i j (by simpa [hz] using h)
  · exact hM i j hz

theorem separated_neg {n r : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) : separated r (-M) := by
  intro i j h
  exact hM i j (by simpa using h)

theorem separated_mul_band {n r s : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) (hN : band s N) : separated (r+s) (M*N) := by
  intro i j hij
  have hs : (∑ k : Fin n, M i k * N k j) ≠ 0 := by simpa [Matrix.mul_apply] using hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm : M i k ≠ 0 := fun e => hk (by simp [e])
  have hn : N k j ≠ 0 := fun e => hk (by simp [e])
  have hb := hN k j hn
  rcases hM i k hm with hh|hh
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem band_mul_separated {n r s : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : band r M) (hN : separated s N) : separated (r+s) (M*N) := by
  intro i j hij
  have hs : (∑ k : Fin n, M i k * N k j) ≠ 0 := by simpa [Matrix.mul_apply] using hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm : M i k ≠ 0 := fun e => hk (by simp [e])
  have hn : N k j ≠ 0 := fun e => hk (by simp [e])
  have hb := hM i k hm
  rcases hN k j hn with hh|hh
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

variable [CompleteSpace A]

def boundaryDefect (n : ℕ) (a b : Laurent A) : Matrix (Fin n) (Fin n) A :=
  finite n (a*b) - finite n a * finite n b

omit [CompleteSpace A] in
theorem separated_boundaryDefect {r : ℕ} (n : ℕ) {a b : Laurent A}
    (ha : radius a r) (hb : radius b r) : separated r (boundaryDefect n a b) := by
  intro i j hij
  by_contra hn
  apply hij
  change coeff (a*b) ((i.val : ℤ)-j.val) - (∑ k : Fin n,
    coeff a ((i.val : ℤ)-k.val)*coeff b ((k.val : ℤ)-j.val)) = 0
  apply sub_eq_zero.mpr
  rw [coeff, Ell1.mul_apply]
  let f (k : Fin n) : Multiplicative ℤ := Multiplicative.ofAdd ((i.val : ℤ)-k.val)
  have hf : Function.Injective f := by
    intro k l e
    apply Fin.ext
    have hh : (i.val : ℤ)-k.val = (i.val : ℤ)-l.val := e
    omega
  have hz (g : Multiplicative ℤ) (hg : g ∉ Finset.univ.image f) :
      a g * b (g⁻¹ * Multiplicative.ofAdd ((i.val : ℤ)-j.val)) = 0 := by
    let k : ℤ := i.val - Multiplicative.toAdd g
    have hk : k < 0 ∨ (n : ℤ) ≤ k := by
      by_contra h
      push Not at h
      have hv : k.toNat < n := by omega
      have eq : f ⟨k.toNat,hv⟩ = g := by
        change (i.val : ℤ) - (k.toNat : ℤ) = Multiplicative.toAdd g
        unfold k at *
        omega
      exact hg (Finset.mem_image.mpr ⟨⟨k.toNat,hv⟩,Finset.mem_univ _,eq⟩)
    have hg' : g = Multiplicative.ofAdd ((i.val : ℤ)-k) := by
      change Multiplicative.toAdd g = (i.val : ℤ)-k
      unfold k; omega
    rw [hg']
    change coeff a ((i.val : ℤ)-k) * coeff b (-((i.val : ℤ)-k)+((i.val : ℤ)-j.val)) = 0
    rw [show -((i.val : ℤ)-k)+((i.val : ℤ)-j.val) = k-(j.val : ℤ) by ring]
    by_cases hz : coeff a ((i.val : ℤ)-k) = 0
    · simp [hz]
    by_cases hz' : coeff b (k-(j.val : ℤ)) = 0
    · simp [hz']
    have e₁ := not_or.mp (fun h => hz (ha _ h))
    have e₂ := not_or.mp (fun h => hz' (hb _ h))
    exfalso
    apply hn
    rcases hk with hk|hk
    · left; constructor <;> omega
    · right; constructor <;> omega
  rw [tsum_eq_sum (s := Finset.univ.image f) hz,
    Finset.sum_image (fun _ _ _ _ e => hf e)]
  apply Finset.sum_congr rfl
  intro k _
  change coeff a ((i.val : ℤ)-k.val) * coeff b (-((i.val : ℤ)-k.val) + ((i.val : ℤ)-j.val)) = _
  rw [show -((i.val : ℤ)-k.val) + ((i.val : ℤ)-j.val) = (k.val : ℤ)-j.val by ring]

section MatrixBounds

variable {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]

omit [CompleteSpace A] in
theorem norm_submatrix_le (M : Matrix ι κ A) (f : ν → ι) (g : τ → κ)
    (hg : Function.Injective g) : ‖M.submatrix f g‖ ≤ ‖M‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  calc
    ∑ j : τ, ‖(M.submatrix f g) i j‖ = ∑ k ∈ Finset.univ.image g, ‖M (f i) k‖ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
      rfl
    _ ≤ ∑ k : κ, ‖M (f i) k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
    _ ≤ ‖M‖ := row_sum_le M (f i)

omit [CompleteSpace A] in
theorem norm_fromBlocks_le (P : Matrix ι κ A) (Q : Matrix ι τ A)
    (R : Matrix ν κ A) (S : Matrix ν τ A) :
    ‖fromBlocks P Q R S‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ + ‖S‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  rintro (i|i)
  · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂]
    have hp := row_sum_le P i
    have hq := row_sum_le Q i
    linarith [norm_nonneg R,norm_nonneg S]
  · simp only [Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    have hr := row_sum_le R i
    have hs := row_sum_le S i
    linarith [norm_nonneg P,norm_nonneg Q]

omit [CompleteSpace A] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ] in
theorem fromBlocks_sub (P P' : Matrix ι κ A) (Q Q' : Matrix ι τ A)
    (R R' : Matrix ν κ A) (S S' : Matrix ν τ A) :
    fromBlocks P Q R S - fromBlocks P' Q' R' S' =
      fromBlocks (P-P') (Q-Q') (R-R') (S-S') := by
  ext (i|i) (j|j) <;> rfl

end MatrixBounds

section Clutch

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) A

def clutchApprox (a b x y : M) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A :=
  fromBlocks (1-x*x) (a*(y+y*y)) (y*b) (y*y)

def clutchBlocks (a b : M) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A :=
  clutchApprox a b (1-a*b) (1-b*a)

omit [CompleteSpace A] in
theorem clutchBlocks_idem (a b : M) : clutchBlocks a b * clutchBlocks a b = clutchBlocks a b := by
  unfold clutchBlocks clutchApprox
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> noncomm_ring

omit [CompleteSpace A] in
theorem norm_sq_sub_sq_le (x y : M) : ‖x*x-y*y‖ ≤ ‖x-y‖ * (‖x‖+‖y‖) := by
  rw [show x*x-y*y = (x-y)*x+y*(x-y) by noncomm_ring, mul_add]
  calc
    ‖(x-y)*x+y*(x-y)‖ ≤ ‖(x-y)*x‖+‖y*(x-y)‖ := norm_add_le _ _
    _ ≤ ‖x-y‖*‖x‖+‖x-y‖*‖y‖ := by rw [mul_comm ‖x-y‖ ‖y‖]; exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

omit [CompleteSpace A] in
theorem norm_clutchApprox_sub_le (a b x y x' y' : M) {ε : ℝ}
    (hx : ‖x-x'‖ ≤ ε) (hy : ‖y-y'‖ ≤ ε) :
    ‖clutchApprox a b x y-clutchApprox a b x' y'‖ ≤
      ε*(‖x‖+‖x'‖ + ‖a‖*(1+‖y‖+‖y'‖) + ‖b‖ + (‖y‖+‖y'‖)) := by
  have hxx : ‖x*x-x'*x'‖ ≤ ε*(‖x‖+‖x'‖) :=
    (norm_sq_sub_sq_le x x').trans (mul_le_mul_of_nonneg_right hx (by positivity))
  have hyy : ‖y*y-y'*y'‖ ≤ ε*(‖y‖+‖y'‖) :=
    (norm_sq_sub_sq_le y y').trans (mul_le_mul_of_nonneg_right hy (by positivity))
  have h01 : ‖a*(y+y*y)-a*(y'+y'*y')‖ ≤ ε*(‖a‖*(1+‖y‖+‖y'‖)) := by
    rw [← mul_sub, show y+y*y-(y'+y'*y') = (y-y')+(y*y-y'*y') by abel]
    calc
      _ ≤ ‖a‖*‖(y-y')+(y*y-y'*y')‖ := norm_mul_le _ _
      _ ≤ ‖a‖*(ε+ε*(‖y‖+‖y'‖)) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hy hyy)) (norm_nonneg _)
      _ = _ := by ring
  have h10 : ‖y*b-y'*b‖ ≤ ε*‖b‖ := by
    rw [← sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have h00 : ‖(1-x*x)-(1-x'*x')‖ ≤ ε*(‖x‖+‖x'‖) := by
    rw [show (1-x*x)-(1-x'*x') = -(x*x-x'*x') by abel,norm_neg]
    exact hxx
  unfold clutchApprox
  rw [fromBlocks_sub]
  exact (norm_fromBlocks_le _ _ _ _).trans (by
    linarith [h00,h01,h10,hyy, show ε*(‖x‖+‖x'‖ + ‖a‖*(1+‖y‖+‖y'‖) + ‖b‖ + (‖y‖+‖y'‖)) =
      ε*(‖x‖+‖x'‖)+ε*(‖a‖*(1+‖y‖+‖y'‖))+ε*‖b‖+ε*(‖y‖+‖y'‖) by ring])

end Clutch

section Cut

variable (m : ℕ)
abbrev Half := Fin m ⊕ Fin m
abbrev Whole := Fin (m+m) ⊕ Fin (m+m)

def cutEquiv : Half m ⊕ Half m ≃ Whole m :=
  (Equiv.sumSumSumComm (Fin m) (Fin m) (Fin m) (Fin m)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def leftIndex (i : Half m) : Whole m := cutEquiv m (.inl i)
def rightIndex (i : Half m) : Whole m := cutEquiv m (.inr i)

@[simp] theorem leftIndex_inl (i : Fin m) : leftIndex m (.inl i) = .inl (Fin.castAdd m i) := rfl
@[simp] theorem leftIndex_inr (i : Fin m) : leftIndex m (.inr i) = .inr (Fin.castAdd m i) := rfl
@[simp] theorem rightIndex_inl (i : Fin m) : rightIndex m (.inl i) = .inl (Fin.natAdd m i) := rfl
@[simp] theorem rightIndex_inr (i : Fin m) : rightIndex m (.inr i) = .inr (Fin.natAdd m i) := rfl

theorem leftIndex_injective : Function.Injective (leftIndex m) :=
  (cutEquiv m).injective.comp Sum.inl_injective

theorem rightIndex_injective : Function.Injective (rightIndex m) :=
  (cutEquiv m).injective.comp Sum.inr_injective

def cutLeft (Q : Matrix (Whole m) (Whole m) A) : Matrix (Half m) (Half m) A :=
  Q.submatrix (leftIndex m) (leftIndex m)

def cutLR (Q : Matrix (Whole m) (Whole m) A) : Matrix (Half m) (Half m) A :=
  Q.submatrix (leftIndex m) (rightIndex m)

def cutRL (Q : Matrix (Whole m) (Whole m) A) : Matrix (Half m) (Half m) A :=
  Q.submatrix (rightIndex m) (leftIndex m)

omit [CompleteSpace A] in
theorem cut_defect {Q : Matrix (Whole m) (Whole m) A} (hQ : Q*Q=Q) :
    cutLeft m Q - cutLeft m Q * cutLeft m Q = cutLR m Q * cutRL m Q := by
  let P := Q.submatrix (cutEquiv m) (cutEquiv m)
  have hP : P*P=P := by
    change Q.submatrix (cutEquiv m) (cutEquiv m) * Q.submatrix (cutEquiv m) (cutEquiv m) = _
    rw [Matrix.submatrix_mul_equiv,hQ]
  have eq : P.toBlocks₁₁ * P.toBlocks₁₁ + P.toBlocks₁₂ * P.toBlocks₂₁ = P.toBlocks₁₁ := by
    have h := congrArg Matrix.toBlocks₁₁ hP
    conv_lhs at h =>
      rw [← Matrix.fromBlocks_toBlocks P, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
    exact h
  change P.toBlocks₁₁ - P.toBlocks₁₁ * P.toBlocks₁₁ = P.toBlocks₁₂ * P.toBlocks₂₁
  exact sub_eq_iff_eq_add.mpr (eq.symm.trans (add_comm _ _))

omit [CompleteSpace A] in
theorem separated_cross_lr {X : Matrix (Fin (m+m)) (Fin (m+m)) A} (hX : separated m X)
    (i j : Fin m) : X (Fin.castAdd m i) (Fin.natAdd m j) = 0 := by
  by_contra h
  rcases hX _ _ h with h' | h' <;> simp at h'
  all_goals omega

omit [CompleteSpace A] in
theorem separated_cross_rl {X : Matrix (Fin (m+m)) (Fin (m+m)) A} (hX : separated m X)
    (i j : Fin m) : X (Fin.natAdd m i) (Fin.castAdd m j) = 0 := by
  by_contra h
  rcases hX _ _ h with h' | h' <;> simp at h'
  all_goals omega

omit [CompleteSpace A] in
theorem cutLR_zero_of_separated {X Y Z W : Matrix (Fin (m+m)) (Fin (m+m)) A}
    (hX : separated m X) (hY : separated m Y) (hZ : separated m Z) (hW : separated m W) :
    cutLR m (fromBlocks (1+X) Y Z W) = 0 := by
  ext (i|i) (j|j)
  · change (1+X) (Fin.castAdd m i) (Fin.natAdd m j) = 0
    rw [Matrix.add_apply, separated_cross_lr m hX, add_zero, Matrix.one_apply]
    split <;> simp_all
    rename_i e
    have h := congrArg Fin.val e
    simp at h
    omega
  · exact separated_cross_lr m hY i j
  · exact separated_cross_lr m hZ i j
  · exact separated_cross_lr m hW i j

omit [CompleteSpace A] in
theorem cutRL_zero_of_separated {X Y Z W : Matrix (Fin (m+m)) (Fin (m+m)) A}
    (hX : separated m X) (hY : separated m Y) (hZ : separated m Z) (hW : separated m W) :
    cutRL m (fromBlocks (1+X) Y Z W) = 0 := by
  ext (i|i) (j|j)
  · change (1+X) (Fin.natAdd m i) (Fin.castAdd m j) = 0
    rw [Matrix.add_apply, separated_cross_rl m hX, add_zero, Matrix.one_apply]
    split <;> simp_all
    rename_i e
    have h := congrArg Fin.val e
    simp at h
    omega
  · exact separated_cross_rl m hY i j
  · exact separated_cross_rl m hZ i j
  · exact separated_cross_rl m hW i j

omit [CompleteSpace A] in
theorem cutLR_norm_le_of_zero {Q Q' : Matrix (Whole m) (Whole m) A}
    (h : cutLR m Q' = 0) : ‖cutLR m Q‖ ≤ ‖Q-Q'‖ := by
  rw [← sub_zero (cutLR m Q), ← h]
  exact norm_submatrix_le (Q-Q') (leftIndex m) (rightIndex m) (rightIndex_injective m)

omit [CompleteSpace A] in
theorem cutRL_norm_le_of_zero {Q Q' : Matrix (Whole m) (Whole m) A}
    (h : cutRL m Q' = 0) : ‖cutRL m Q‖ ≤ ‖Q-Q'‖ := by
  rw [← sub_zero (cutRL m Q), ← h]
  exact norm_submatrix_le (Q-Q') (rightIndex m) (leftIndex m) (leftIndex_injective m)

end Cut

section Index

variable [NormOneClass A]

def errorFactor (M : ℝ) : ℝ := 2*(1+3*M^2) + M*(2+3*M^2) + M

def leftClutch (m : ℕ) (a b : Laurent A) : Matrix (Half m) (Half m) A :=
  cutLeft m (clutchBlocks (finite (m+m) a) (finite (m+m) b))

theorem norm_leftClutch_defect_le {m r : ℕ} {a b : Laurent A} {M ε : ℝ}
    (hm : 3*r < m) (ha : radius a r) (hb : radius b r)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M)
    (hab : ‖a*b-1‖ ≤ ε) (hba : ‖b*a-1‖ ≤ ε) :
    ‖leftClutch m a b - leftClutch m a b * leftClutch m a b‖ ≤
      (ε * errorFactor M)^2 := by
  let n := m+m
  let A₀ := finite n a
  let B₀ := finite n b
  let E := 1-A₀*B₀
  let D := 1-B₀*A₀
  let E₀ := boundaryDefect n a b
  let D₀ := boundaryDefect n b a
  let Q := clutchBlocks A₀ B₀
  let Q₀ := clutchApprox A₀ B₀ E₀ D₀
  have hE : ‖E-E₀‖ ≤ ε := by
    have he : E-E₀ = finite n (1-a*b) := by
      unfold E E₀ boundaryDefect A₀ B₀
      rw [finite_sub,finite_one]
      abel
    rw [he]
    refine (norm_finite_le _ _).trans ?_
    rwa [← norm_neg, neg_sub]
  have hD : ‖D-D₀‖ ≤ ε := by
    have he : D-D₀ = finite n (1-b*a) := by
      unfold D D₀ boundaryDefect A₀ B₀
      rw [finite_sub,finite_one]
      abel
    rw [he]
    refine (norm_finite_le _ _).trans ?_
    rwa [← norm_neg, neg_sub]
  have ha₀ : ‖A₀‖ ≤ M := (norm_finite_le n a).trans hna
  have hb₀ : ‖B₀‖ ≤ M := (norm_finite_le n b).trans hnb
  have hprod : ‖a*b‖ ≤ M^2 := (norm_mul_le a b).trans (by nlinarith [mul_le_mul hna hnb (norm_nonneg b) hM])
  have hprod' : ‖b*a‖ ≤ M^2 := (norm_mul_le b a).trans (by nlinarith [mul_le_mul hnb hna (norm_nonneg a) hM])
  have hprod₀ : ‖A₀*B₀‖ ≤ M^2 := (norm_mul_le _ _).trans (by nlinarith [mul_le_mul ha₀ hb₀ (norm_nonneg B₀) hM])
  have hprod₀' : ‖B₀*A₀‖ ≤ M^2 := (norm_mul_le _ _).trans (by nlinarith [mul_le_mul hb₀ ha₀ (norm_nonneg A₀) hM])
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have hEn : ‖E‖ ≤ 1+M^2 := by
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hDn : ‖D‖ ≤ 1+M^2 := by
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hE₀n : ‖E₀‖ ≤ 2*M^2 := by
    unfold E₀ boundaryDefect
    exact (norm_sub_le _ _).trans (by linarith [(norm_finite_le n (a*b)).trans hprod])
  have hD₀n : ‖D₀‖ ≤ 2*M^2 := by
    unfold D₀ boundaryDefect
    exact (norm_sub_le _ _).trans (by linarith [(norm_finite_le n (b*a)).trans hprod'])
  have hclose : ‖Q-Q₀‖ ≤ ε * errorFactor M := by
    refine (norm_clutchApprox_sub_le A₀ B₀ E D E₀ D₀ hE hD).trans ?_
    apply mul_le_mul_of_nonneg_left _ hε
    unfold errorFactor
    have hc : ‖A₀‖*(1+‖D‖+‖D₀‖) ≤ M*(2+3*M^2) :=
      mul_le_mul ha₀ (by linarith) (by positivity) hM
    linarith
  have hEs : separated r E₀ := separated_boundaryDefect n ha hb
  have hDs : separated r D₀ := separated_boundaryDefect n hb ha
  have hEss : separated (2*r) (E₀*E₀) := by
    simpa [two_mul] using separated_mul_band hEs (separated_band hEs)
  have hDss : separated (2*r) (D₀*D₀) := by
    simpa [two_mul] using separated_mul_band hDs (separated_band hDs)
  have h01 : separated m (A₀*(D₀+D₀*D₀)) := by
    apply separated_mono (band_mul_separated (band_finite ha n)
      (separated_add (separated_mono hDs (by omega : r ≤ 2*r)) hDss))
    omega
  have h10 : separated m (D₀*B₀) := by
    apply separated_mono (separated_mul_band hDs (band_finite hb n))
    omega
  have h00 : separated m (-(E₀*E₀)) := separated_mono (separated_neg hEss) (by omega)
  have h11 : separated m (D₀*D₀) := separated_mono hDss (by omega)
  have hQl : cutLR m Q₀ = 0 := by
    change cutLR m (fromBlocks (1-E₀*E₀) (A₀*(D₀+D₀*D₀)) (D₀*B₀) (D₀*D₀)) = 0
    rw [sub_eq_add_neg]
    exact cutLR_zero_of_separated m h00 h01 h10 h11
  have hQr : cutRL m Q₀ = 0 := by
    change cutRL m (fromBlocks (1-E₀*E₀) (A₀*(D₀+D₀*D₀)) (D₀*B₀) (D₀*D₀)) = 0
    rw [sub_eq_add_neg]
    exact cutRL_zero_of_separated m h00 h01 h10 h11
  have hl := (cutLR_norm_le_of_zero m (Q := Q) hQl).trans hclose
  have hr := (cutRL_norm_le_of_zero m (Q := Q) hQr).trans hclose
  change ‖cutLeft m Q-cutLeft m Q*cutLeft m Q‖ ≤ _
  rw [cut_defect m (clutchBlocks_idem A₀ B₀),pow_two]
  have hf : 0 ≤ ε * errorFactor M := by unfold errorFactor; positivity
  exact (norm_mul_le _ _).trans (mul_le_mul hl hr (norm_nonneg _) hf)

def indexProjection (m : ℕ) (a b : Laurent A) : Matrix (Half m) (Half m) A :=
  idemFix (leftClutch m a b)

theorem indexProjection_idem {m r : ℕ} {a b : Laurent A} {M ε : ℝ}
    (hm : 3*r < m) (ha : radius a r) (hb : radius b r)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M)
    (hab : ‖a*b-1‖ ≤ ε) (hba : ‖b*a-1‖ ≤ ε) (hs : ε * errorFactor M < 1/2) :
    indexProjection m a b * indexProjection m a b = indexProjection m a b := by
  apply idemFix_mul_self
  have h := norm_leftClutch_defect_le hm ha hb hM hε hna hnb hab hba
  have hp : 0 ≤ ε * errorFactor M := by unfold errorFactor; positivity
  nlinarith

end Index

section Continuous

variable [NormOneClass A] {Z : Type*} [TopologicalSpace Z]

omit [NormOneClass A] in
theorem continuous_finite {a : Z → Laurent A} (ha : Continuous a) (n : ℕ) :
    Continuous fun z => finite n (a z) := by
  apply continuous_matrix
  intro i j
  exact (Ell1.continuous_eval (Multiplicative.ofAdd ((i.val : ℤ)-j.val))).comp ha

omit [NormOneClass A] in
theorem continuous_leftClutch {a b : Z → Laurent A} (ha : Continuous a) (hb : Continuous b) (m : ℕ) :
    Continuous fun z => leftClutch m (a z) (b z) := by
  have hA := continuous_finite ha (m+m)
  have hB := continuous_finite hb (m+m)
  have hE : Continuous fun z => (1 : Matrix (Fin (m+m)) (Fin (m+m)) A) - finite (m+m) (a z) * finite (m+m) (b z) :=
    continuous_const.sub (hA.mul hB)
  have hD : Continuous fun z => (1 : Matrix (Fin (m+m)) (Fin (m+m)) A) - finite (m+m) (b z) * finite (m+m) (a z) :=
    continuous_const.sub (hB.mul hA)
  exact (((continuous_const (y := (1 : Matrix (Fin (m+m)) (Fin (m+m)) A))).sub (hE.mul hE)).matrix_fromBlocks
    (hA.mul (hD.add (hD.mul hD))) (hD.mul hB) (hD.mul hD)).matrix_submatrix _ _

theorem continuous_indexProjection {m r : ℕ} {a b : Z → Laurent A} {M ε : ℝ}
    (hm : 3*r < m) (ha : Continuous a) (hb : Continuous b)
    (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hna : ∀ z, ‖a z‖ ≤ M) (hnb : ∀ z, ‖b z‖ ≤ M)
    (hab : ∀ z, ‖a z*b z-1‖ ≤ ε) (hba : ∀ z, ‖b z*a z-1‖ ≤ ε)
    (hs : ε*errorFactor M < 1/2) : Continuous fun z => indexProjection m (a z) (b z) := by
  apply continuous_idemFix_matrix (continuous_leftClutch ha hb m)
  intro z
  have h := norm_leftClutch_defect_le hm (hra z) (hrb z) hM hε (hna z) (hnb z) (hab z) (hba z)
  have hp : 0 ≤ ε*errorFactor M := by unfold errorFactor; positivity
  nlinarith

end Continuous

section Monomial

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) A

def monomial (p : A) (k : ℤ) : Laurent A :=
  Ell1.single 1 (1-p) + Ell1.single (Multiplicative.ofAdd k) p

def diag (p : A) : M := Matrix.diagonal fun _ => p

def forward (p : A) : M := fun i j => if i.val = j.val+1 then p else 0

def backward (p : A) : M := fun i j => if j.val = i.val+1 then p else 0

def first (p : A) : M := Matrix.diagonal fun i => if i.val = 0 then p else 0

def last (p : A) : M := Matrix.diagonal fun i => if i.val+1 = n then p else 0

omit [CompleteSpace A] in
private theorem finite_single (k : ℤ) (p : A) : finite n (Ell1.single (Multiplicative.ofAdd k) p) =
    fun i j => if (i.val : ℤ)-j.val = k then p else 0 := by
  ext i j
  change coeff (Ell1.single (Multiplicative.ofAdd k) p) ((i.val : ℤ)-j.val) = _
  rw [coeff,Ell1.single_apply]
  rfl

theorem finite_monomial_pos (p : A) : finite n (monomial p 1) = diag n (1-p) + forward n p := by
  rw [monomial,finite_add,show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    finite_single,finite_single]
  ext i j
  have h₀ : (i.val : ℤ)-j.val = 0 ↔ i = j := by
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; omega
  have h₁ : (i.val : ℤ)-j.val = 1 ↔ i.val = j.val+1 := by omega
  change (if (i.val : ℤ)-j.val = 0 then 1-p else 0) + (if (i.val : ℤ)-j.val = 1 then p else 0) = _
  simp [diag,forward,Matrix.diagonal_apply,h₀,h₁]

theorem finite_monomial_neg (p : A) : finite n (monomial p (-1)) = diag n (1-p) + backward n p := by
  rw [monomial,finite_add,show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    finite_single,finite_single]
  ext i j
  have h₀ : (i.val : ℤ)-j.val = 0 ↔ i = j := by
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; omega
  have h₁ : (i.val : ℤ)-j.val = -1 ↔ j.val = i.val+1 := by omega
  change (if (i.val : ℤ)-j.val = 0 then 1-p else 0) + (if (i.val : ℤ)-j.val = -1 then p else 0) = _
  simp [diag,backward,Matrix.diagonal_apply,h₀,h₁]

omit [CompleteSpace A] in
theorem diag_mul_forward (p q : A) : diag n p * forward n q = forward n (p*q) := by
  ext i j
  rw [diag,Matrix.diagonal_mul]
  simp [forward,mul_ite]

omit [CompleteSpace A] in
theorem forward_mul_diag (p q : A) : forward n p * diag n q = forward n (p*q) := by
  ext i j
  rw [diag,Matrix.mul_diagonal]
  simp [forward,ite_mul]

omit [CompleteSpace A] in
theorem diag_mul_backward (p q : A) : diag n p * backward n q = backward n (p*q) := by
  ext i j
  rw [diag,Matrix.diagonal_mul]
  simp [backward,mul_ite]

omit [CompleteSpace A] in
theorem backward_mul_diag (p q : A) : backward n p * diag n q = backward n (p*q) := by
  ext i j
  rw [diag,Matrix.mul_diagonal]
  simp [backward,ite_mul]

omit [CompleteSpace A] in
theorem forward_mul_backward (p q : A) : forward n p * backward n q = diag n (p*q) - first n (p*q) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0
    · have hz (k : Fin n) : forward n p i k * backward n q k i = 0 := by
        simp [forward,backward,hi]
      simp [hz,diag,first,hi]
    · let k : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have hk : i.val = k.val+1 := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp [forward,backward,hk,diag,first]
      · intro l _ hl
        have he : i.val ≠ l.val+1 := by intro h; apply hl; apply Fin.ext; omega
        simp [forward,backward,he]
      · simp
  · have hz (k : Fin n) : forward n p i k * backward n q k j = 0 := by
      by_cases h : i.val = k.val+1
      · have h' : j.val ≠ k.val+1 := by intro e; apply hij; apply Fin.ext; omega
        simp [forward,backward,h,h']
      · simp [forward,h]
    simp [hz,diag,first,hij]

omit [CompleteSpace A] in
theorem backward_mul_forward (p q : A) : backward n p * forward n q = diag n (p*q) - last n (p*q) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val+1 = n
    · have hz (k : Fin n) : backward n p i k * forward n q k i = 0 := by
        have h : k.val ≠ i.val+1 := by have := k.isLt; omega
        simp [backward,h]
      simp [hz,diag,last,hi]
    · let k : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩
      have hk : k.val = i.val+1 := rfl
      rw [Finset.sum_eq_single k]
      · simp [forward,backward,hk,diag,last,hi]
      · intro l _ hl
        have he : l.val ≠ i.val+1 := by intro h; apply hl; apply Fin.ext; omega
        simp [backward,he]
      · simp
  · have hz (k : Fin n) : backward n p i k * forward n q k j = 0 := by
      by_cases h : k.val = i.val+1
      · have h' : k.val ≠ j.val+1 := by intro e; apply hij; apply Fin.ext; omega
        have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
        simp [forward,backward,h,hv]
      · simp [backward,h]
    simp [hz,diag,last,hij]

omit [CompleteSpace A] in
theorem diag_mul_diag (p q : A) : diag n p * diag n q = diag n (p*q) := by
  exact Matrix.diagonal_mul_diagonal _ _

omit [CompleteSpace A] in
theorem diag_one : diag n (1 : A) = 1 := Matrix.diagonal_one

omit [CompleteSpace A] in
theorem diag_add (p q : A) : diag n p + diag n q = diag n (p+q) := by
  ext i j
  by_cases h : i = j <;> simp [diag,h]

omit [CompleteSpace A] in
@[simp] theorem forward_zero : forward n (0 : A) = 0 := by ext i j; simp [forward]
omit [CompleteSpace A] in
@[simp] theorem backward_zero : backward n (0 : A) = 0 := by ext i j; simp [backward]

omit [CompleteSpace A] in
theorem first_idem {p : A} (hp : p*p=p) : first n p * first n p = first n p := by
  unfold first
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [CompleteSpace A] in
theorem last_idem {p : A} (hp : p*p=p) : last n p * last n p = last n p := by
  unfold last
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [CompleteSpace A] in
private theorem diag_mul_last_zero {p q : A} (hpq : p*q=0) : diag n p * last n q = 0 := by
  ext i j
  rw [diag,last,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val+1=n <;> simp_all
  · simp [h]

omit [CompleteSpace A] in
private theorem last_mul_diag_zero {p q : A} (hpq : p*q=0) : last n p * diag n q = 0 := by
  ext i j
  rw [diag,last,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val+1=n <;> simp_all
  · simp [h]

omit [CompleteSpace A] in
private theorem diag_mul_first_zero {p q : A} (hpq : p*q=0) : diag n p * first n q = 0 := by
  ext i j
  rw [diag,first,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val=0 <;> simp_all
  · simp [h]

omit [CompleteSpace A] in
private theorem first_mul_diag_zero {p q : A} (hpq : p*q=0) : first n p * diag n q = 0 := by
  ext i j
  rw [diag,first,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val=0 <;> simp_all
  · simp [h]

omit [CompleteSpace A] in
private theorem forward_mul_last_zero (p q : A) : forward n p * last n q = 0 := by
  ext i j
  rw [last,Matrix.mul_diagonal]
  by_cases h : j.val+1=n
  · have hi : i.val ≠ n := ne_of_lt i.isLt
    simp [forward,h,hi]
  · simp [h]

omit [CompleteSpace A] in
private theorem last_mul_backward_zero (p q : A) : last n p * backward n q = 0 := by
  ext i j
  rw [last,Matrix.diagonal_mul]
  by_cases h : i.val+1=n
  · have hj : j.val ≠ n := ne_of_lt j.isLt
    simp [backward,h,hj]
  · simp [h]

omit [CompleteSpace A] in
private theorem backward_mul_first_zero (p q : A) : backward n p * first n q = 0 := by
  ext i j
  rw [first,Matrix.mul_diagonal]
  by_cases h : j.val=0
  · simp [backward,h]
  · simp [h]

omit [CompleteSpace A] in
private theorem first_mul_forward_zero (p q : A) : first n p * forward n q = 0 := by
  ext i j
  rw [first,Matrix.diagonal_mul]
  by_cases h : i.val=0
  · simp [forward,h]
  · simp [h]

theorem finite_monomial_mul_neg {p : A} (hp : p*p=p) :
    finite n (monomial p 1) * finite n (monomial p (-1)) = 1-first n p := by
  have hq : (1-p)*(1-p)=1-p := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hp]
    abel
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [finite_monomial_pos,finite_monomial_neg,add_mul,mul_add,mul_add,diag_mul_diag,
    diag_mul_backward,forward_mul_diag,forward_mul_backward,hq,hpq,hqp,hp,
    forward_zero,backward_zero,add_zero,zero_add,← add_sub_assoc,diag_add,sub_add_cancel,diag_one]

theorem finite_monomial_mul_pos {p : A} (hp : p*p=p) :
    finite n (monomial p (-1)) * finite n (monomial p 1) = 1-last n p := by
  have hq : (1-p)*(1-p)=1-p := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hp]
    abel
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [finite_monomial_neg,finite_monomial_pos,add_mul,mul_add,mul_add,diag_mul_diag,
    diag_mul_forward,backward_mul_diag,backward_mul_forward,hq,hpq,hqp,hp,
    backward_zero,forward_zero,add_zero,zero_add,← add_sub_assoc,diag_add,sub_add_cancel,diag_one]

theorem clutch_monomial_pos {p : A} (hp : p*p=p) :
    clutchBlocks (finite n (monomial p 1)) (finite n (monomial p (-1))) =
      fromBlocks (1-first n p) 0 0 (last n p) := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hl : finite n (monomial p 1) * last n p = 0 := by
    rw [finite_monomial_pos,add_mul,diag_mul_last_zero n hqp,forward_mul_last_zero,zero_add]
  have hr : last n p * finite n (monomial p (-1)) = 0 := by
    rw [finite_monomial_neg,mul_add,last_mul_diag_zero n hpq,last_mul_backward_zero,zero_add]
  unfold clutchBlocks
  rw [finite_monomial_mul_neg n hp,finite_monomial_mul_pos n hp,sub_sub_cancel,sub_sub_cancel]
  unfold clutchApprox
  rw [first_idem n hp,last_idem n hp,mul_add,hl,zero_add,hr]

theorem clutch_monomial_neg {p : A} (hp : p*p=p) :
    clutchBlocks (finite n (monomial p (-1))) (finite n (monomial p 1)) =
      fromBlocks (1-last n p) 0 0 (first n p) := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hl : finite n (monomial p (-1)) * first n p = 0 := by
    rw [finite_monomial_neg,add_mul,diag_mul_first_zero n hqp,backward_mul_first_zero,zero_add]
  have hr : first n p * finite n (monomial p 1) = 0 := by
    rw [finite_monomial_pos,mul_add,first_mul_diag_zero n hpq,first_mul_forward_zero,zero_add]
  unfold clutchBlocks
  rw [finite_monomial_mul_pos n hp,finite_monomial_mul_neg n hp,sub_sub_cancel,sub_sub_cancel]
  unfold clutchApprox
  rw [last_idem n hp,first_idem n hp,mul_add,hl,zero_add,hr]

end Monomial

section MonomialCut

variable (m : ℕ)
local notation "M" => Matrix (Fin (m+m)) (Fin (m+m)) A

omit [NormedRing A] [CompleteSpace A] in
private theorem cutLeft_fromBlocks (P Q R S : M) :
    cutLeft m (fromBlocks P Q R S) = fromBlocks
      (P.submatrix (Fin.castAdd m) (Fin.castAdd m)) (Q.submatrix (Fin.castAdd m) (Fin.castAdd m))
      (R.submatrix (Fin.castAdd m) (Fin.castAdd m)) (S.submatrix (Fin.castAdd m) (Fin.castAdd m)) := by
  ext (i|i) (j|j) <;> rfl

omit [CompleteSpace A] in
private theorem first_submatrix (p : A) :
    (first (m+m) p).submatrix (Fin.castAdd m) (Fin.castAdd m) = first m p := by
  ext i j
  change (first (m+m) p) (Fin.castAdd m i) (Fin.castAdd m j) = _
  have h : Fin.castAdd m i = Fin.castAdd m j ↔ i = j :=
    (Fin.castAdd_injective (n := m) (m := m)).eq_iff
  simp [first,Matrix.diagonal_apply,h]

omit [CompleteSpace A] in
private theorem last_submatrix (_hm : 0 < m) (p : A) :
    (last (m+m) p).submatrix (Fin.castAdd m) (Fin.castAdd m) = 0 := by
  ext i j
  change (last (m+m) p) (Fin.castAdd m i) (Fin.castAdd m j) = 0
  have h : i.val+1 ≠ m+m := by have := i.isLt; omega
  simp [last,Matrix.diagonal_apply,h]

omit [CompleteSpace A] in
private theorem one_submatrix : (1 : M).submatrix (Fin.castAdd m) (Fin.castAdd m) = 1 := by
  ext i j
  change (1 : M) (Fin.castAdd m i) (Fin.castAdd m j) = (1 : Matrix (Fin m) (Fin m) A) i j
  have h : Fin.castAdd m i = Fin.castAdd m j ↔ i = j :=
    (Fin.castAdd_injective (n := m) (m := m)).eq_iff
  simp [Matrix.one_apply,h]

theorem leftClutch_monomial_pos {p : A} (hm : 0 < m) (hp : p*p=p) :
    leftClutch m (monomial p 1) (monomial p (-1)) = fromBlocks (1-first m p) 0 0 0 := by
  rw [leftClutch,clutch_monomial_pos (m+m) hp,cutLeft_fromBlocks]
  change fromBlocks ((1 : M).submatrix _ _ - (first (m+m) p).submatrix _ _) _ _ _ = _
  rw [one_submatrix,first_submatrix,last_submatrix m hm]
  rfl

theorem leftClutch_monomial_neg {p : A} (hm : 0 < m) (hp : p*p=p) :
    leftClutch m (monomial p (-1)) (monomial p 1) = fromBlocks 1 0 0 (first m p) := by
  rw [leftClutch,clutch_monomial_neg (m+m) hp,cutLeft_fromBlocks]
  change fromBlocks ((1 : M).submatrix _ _ - (last (m+m) p).submatrix _ _) _ _ _ = _
  rw [one_submatrix,last_submatrix m hm,first_submatrix,sub_zero]
  rfl

variable [NormOneClass A]

omit [NormOneClass A] in
theorem indexProjection_monomial_pos {p : A} (hm : 0 < m) (hp : p*p=p) :
    indexProjection m (monomial p 1) (monomial p (-1)) = fromBlocks (1-first m p) 0 0 0 := by
  unfold indexProjection
  rw [leftClutch_monomial_pos m hm hp]
  apply idemFix_of_idem
  rw [fromBlocks_multiply]
  congr 1 <;> simp [mul_sub,sub_mul,first_idem m hp]

omit [NormOneClass A] in
theorem indexProjection_monomial_neg {p : A} (hm : 0 < m) (hp : p*p=p) :
    indexProjection m (monomial p (-1)) (monomial p 1) = fromBlocks 1 0 0 (first m p) := by
  unfold indexProjection
  rw [leftClutch_monomial_neg m hm hp]
  apply idemFix_of_idem
  rw [fromBlocks_multiply]
  congr 1 <;> simp [first_idem m hp]

end MonomialCut

section Pair

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) A

def pairMonomial (p q : A) (k : ℤ) : Laurent A :=
  monomial p k + monomial q (-k) - 1

private theorem finite_pair_pos (p q : A) : finite n (pairMonomial p q 1) =
    finite n (monomial p 1)+finite n (monomial q (-1))-1 := by
  rw [pairMonomial,finite_sub,finite_add,finite_one]

private theorem finite_pair_neg (p q : A) : finite n (pairMonomial p q (-1)) =
    finite n (monomial p (-1))+finite n (monomial q 1)-1 := by
  simp only [pairMonomial,neg_neg,finite_sub,finite_add,finite_one]

omit [CompleteSpace A] in
private theorem diag_one_sub (p : A) : diag n (1-p)=1-diag n p := by
  ext i j
  by_cases h : i=j <;> simp [diag,h]

private theorem deviation_pos (p : A) : finite n (monomial p 1)-1 = forward n p-diag n p := by
  rw [finite_monomial_pos,diag_one_sub]
  abel

private theorem deviation_neg (p : A) : finite n (monomial p (-1))-1 = backward n p-diag n p := by
  rw [finite_monomial_neg,diag_one_sub]
  abel

private def signedPattern (p : A) (U : M) : Prop :=
  ∀ i j, U i j=0 ∨ U i j=p ∨ U i j=-p

omit [CompleteSpace A] in
private theorem signedPattern_mul_zero {p q : A} {U V : M} (hpq : p*q=0)
    (hU : signedPattern n p U) (hV : signedPattern n q V) : U*V=0 := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k : Fin n, U i k * V k j=0
  apply Finset.sum_eq_zero
  intro k _
  rcases hU i k with h|h|h <;> rcases hV k j with h'|h'|h' <;> simp [h,h',hpq]

private theorem deviation_pos_pattern (p : A) : signedPattern n p (finite n (monomial p 1)-1) := by
  rw [deviation_pos]
  intro i j
  by_cases h : i=j
  · subst j
    simp [forward,diag]
  · by_cases h' : i.val=j.val+1 <;> simp [forward,diag,h,h']

private theorem deviation_neg_pattern (p : A) : signedPattern n p (finite n (monomial p (-1))-1) := by
  rw [deviation_neg]
  intro i j
  by_cases h : i=j
  · subst j
    simp [backward,diag]
  · by_cases h' : j.val=i.val+1 <;> simp [backward,diag,h,h']

omit [CompleteSpace A] in
private theorem first_pattern (p : A) : signedPattern n p (first n p) := by
  intro i j
  by_cases h : i=j
  · subst j; by_cases h' : i.val=0 <;> simp [first,h']
  · simp [first,h]

omit [CompleteSpace A] in
private theorem last_pattern (p : A) : signedPattern n p (last n p) := by
  intro i j
  by_cases h : i=j
  · subst j; by_cases h' : i.val+1=n <;> simp [last,h']
  · simp [last,h]

private theorem pair_product_identity {R : Type*} [Ring R] (a b c d : R)
    (h₁ : (a-1)*(d-1)=0) (h₂ : (b-1)*(c-1)=0) :
    (a+b-1)*(c+d-1)=a*c+b*d-1 := by
  calc
    _ = a*c+b*d-1 + ((a-1)*(d-1)+(b-1)*(c-1)) := by noncomm_ring
    _ = _ := by simp [h₁,h₂]

theorem finite_pair_mul_neg {p q : A} (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    finite n (pairMonomial p q 1) * finite n (pairMonomial p q (-1)) = 1-first n p-last n q := by
  rw [finite_pair_pos,finite_pair_neg,pair_product_identity]
  · rw [finite_monomial_mul_neg n hp,finite_monomial_mul_pos n hq]; abel
  · exact signedPattern_mul_zero n hpq (deviation_pos_pattern n p) (deviation_pos_pattern n q)
  · exact signedPattern_mul_zero n hqp (deviation_neg_pattern n q) (deviation_neg_pattern n p)

theorem finite_pair_mul_pos {p q : A} (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    finite n (pairMonomial p q (-1)) * finite n (pairMonomial p q 1) = 1-last n p-first n q := by
  rw [finite_pair_neg,finite_pair_pos,pair_product_identity]
  · rw [finite_monomial_mul_pos n hp,finite_monomial_mul_neg n hq]; abel
  · exact signedPattern_mul_zero n hpq (deviation_neg_pattern n p) (deviation_neg_pattern n q)
  · exact signedPattern_mul_zero n hqp (deviation_pos_pattern n q) (deviation_pos_pattern n p)

private theorem positive_last_zero {p : A} (hp : p*p=p) : finite n (monomial p 1)*last n p=0 := by
  have h : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [finite_monomial_pos,add_mul,diag_mul_last_zero n h,forward_mul_last_zero,zero_add]

private theorem negative_first_zero {p : A} (hp : p*p=p) : finite n (monomial p (-1))*first n p=0 := by
  have h : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [finite_monomial_neg,add_mul,diag_mul_first_zero n h,backward_mul_first_zero,zero_add]

private theorem last_negative_zero {p : A} (hp : p*p=p) : last n p*finite n (monomial p (-1))=0 := by
  have h : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  rw [finite_monomial_neg,mul_add,last_mul_diag_zero n h,last_mul_backward_zero,zero_add]

private theorem first_positive_zero {p : A} (hp : p*p=p) : first n p*finite n (monomial p 1)=0 := by
  have h : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  rw [finite_monomial_pos,mul_add,first_mul_diag_zero n h,first_mul_forward_zero,zero_add]

theorem clutch_pair_pos {p q : A} (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    clutchBlocks (finite n (pairMonomial p q 1)) (finite n (pairMonomial p q (-1))) =
      fromBlocks (1-(first n p+last n q)) 0 0 (last n p+first n q) := by
  let a := finite n (pairMonomial p q 1)
  let b := finite n (pairMonomial p q (-1))
  let E := first n p+last n q
  let D := last n p+first n q
  have he : 1-a*b=E := by dsimp [a,b,E]; rw [finite_pair_mul_neg n hp hq hpq hqp]; abel
  have hd : 1-b*a=D := by dsimp [a,b,D]; rw [finite_pair_mul_pos n hp hq hpq hqp]; abel
  have hE : E*E=E := by
    dsimp [E]
    rw [add_mul,mul_add,mul_add,first_idem n hp,last_idem n hq,
      signedPattern_mul_zero n hpq (first_pattern n p) (last_pattern n q),
      signedPattern_mul_zero n hqp (last_pattern n q) (first_pattern n p),add_zero,zero_add]
  have hD : D*D=D := by
    dsimp [D]
    rw [add_mul,mul_add,mul_add,last_idem n hp,first_idem n hq,
      signedPattern_mul_zero n hpq (last_pattern n p) (first_pattern n q),
      signedPattern_mul_zero n hqp (first_pattern n q) (last_pattern n p),add_zero,zero_add]
  have hal : a*last n p=0 := by
    dsimp [a]; rw [finite_pair_pos]
    calc
      _ = finite n (monomial p 1)*last n p+(finite n (monomial q (-1))-1)*last n p := by noncomm_ring
      _ = _ := by rw [positive_last_zero n hp,signedPattern_mul_zero n hqp (deviation_neg_pattern n q) (last_pattern n p),add_zero]
  have har : a*first n q=0 := by
    dsimp [a]; rw [finite_pair_pos]
    calc
      _ = (finite n (monomial p 1)-1)*first n q+finite n (monomial q (-1))*first n q := by noncomm_ring
      _ = _ := by rw [negative_first_zero n hq,signedPattern_mul_zero n hpq (deviation_pos_pattern n p) (first_pattern n q),add_zero]
  have hbl : last n p*b=0 := by
    dsimp [b]; rw [finite_pair_neg]
    calc
      _ = last n p*finite n (monomial p (-1))+last n p*(finite n (monomial q 1)-1) := by noncomm_ring
      _ = _ := by rw [last_negative_zero n hp,signedPattern_mul_zero n hpq (last_pattern n p) (deviation_pos_pattern n q),add_zero]
  have hbr : first n q*b=0 := by
    dsimp [b]; rw [finite_pair_neg]
    calc
      _ = first n q*(finite n (monomial p (-1))-1)+first n q*finite n (monomial q 1) := by noncomm_ring
      _ = _ := by rw [first_positive_zero n hq,signedPattern_mul_zero n hqp (first_pattern n q) (deviation_neg_pattern n p),add_zero]
  have hAD : a*D=0 := by dsimp [D]; rw [mul_add,hal,har,add_zero]
  have hDB : D*b=0 := by dsimp [D]; rw [add_mul,hbl,hbr,add_zero]
  change clutchBlocks a b=fromBlocks (1-E) 0 0 D
  unfold clutchBlocks
  rw [he,hd]
  unfold clutchApprox
  rw [hE,hD,mul_add,hAD,add_zero,hDB]

end Pair

section PairCut

variable (m : ℕ)
local notation "M" => Matrix (Fin (m+m)) (Fin (m+m)) A

theorem leftClutch_pair_pos {p q : A} (hm : 0 < m) (hp : p*p=p) (hq : q*q=q)
    (hpq : p*q=0) (hqp : q*p=0) :
    leftClutch m (pairMonomial p q 1) (pairMonomial p q (-1)) =
      fromBlocks (1-first m p) 0 0 (first m q) := by
  rw [leftClutch,clutch_pair_pos (m+m) hp hq hpq hqp,cutLeft_fromBlocks]
  change fromBlocks ((1 : M).submatrix _ _ - ((first (m+m) p).submatrix _ _ +
    (last (m+m) q).submatrix _ _)) _ _
    ((last (m+m) p).submatrix _ _ + (first (m+m) q).submatrix _ _) = _
  rw [one_submatrix,first_submatrix,last_submatrix m hm,last_submatrix m hm,first_submatrix,add_zero,zero_add]
  rfl

variable [NormOneClass A]

omit [NormOneClass A] in
theorem indexProjection_pair_pos {p q : A} (hm : 0 < m) (hp : p*p=p) (hq : q*q=q)
    (hpq : p*q=0) (hqp : q*p=0) :
    indexProjection m (pairMonomial p q 1) (pairMonomial p q (-1)) =
      fromBlocks (1-first m p) 0 0 (first m q) := by
  unfold indexProjection
  rw [leftClutch_pair_pos m hm hp hq hpq hqp]
  apply idemFix_of_idem
  rw [fromBlocks_multiply]
  congr 1 <;> simp [mul_sub,sub_mul,first_idem m hp,first_idem m hq]

end PairCut

end Bost.KTheory.Toeplitz

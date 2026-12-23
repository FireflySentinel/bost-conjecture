module

public import Bost.Lafforgue.Geometry.Frob
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def dexp (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  fderiv ℝ (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) A

theorem hasStrictFDerivAt_exp (A : Matrix ι ι ℝ) :
    HasStrictFDerivAt (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (dexp A) A :=
  (NormedSpace.exp_analytic A).hasStrictFDerivAt

theorem hasFDerivAt_exp (A : Matrix ι ι ℝ) :
    HasFDerivAt (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (dexp A) A :=
  (hasStrictFDerivAt_exp A).hasFDerivAt

omit [DecidableEq ι] in
theorem hasDerivAt_line (A W : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ => A + s • W) W 0 := by
  have h := HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) W)
  simp only [id_eq, one_smul] at h
  exact h

theorem hasDerivAt_exp_line (A W : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • W)) (dexp A W) 0 := by
  have h2 : HasFDerivAt (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (dexp A) (A + (0 : ℝ) • W) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_exp A
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 (hasDerivAt_line A W)

theorem dexp_of_commute {D W : Matrix ι ι ℝ} (h : Commute D W) :
    dexp D W = NormedSpace.exp D * W := by
  have e : (fun s : ℝ => NormedSpace.exp (D + s • W)) =
      fun s => NormedSpace.exp D * NormedSpace.exp (s • W) :=
    funext fun s => Matrix.exp_add_of_commute D (s • W) (h.smul_right s)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp D * NormedSpace.exp (s • W))
      (NormedSpace.exp D * (NormedSpace.exp ((0 : ℝ) • W) * W)) 0 :=
    HasDerivAt.const_mul (NormedSpace.exp D) (hasDerivAt_exp_smul_const W (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h2
  exact HasDerivAt.unique (hasDerivAt_exp_line D W) (e ▸ h2)

theorem dexp_conj {S S' : Matrix ι ι ℝ} (h1 : S * S' = 1) (h2 : S' * S = 1)
    (D W : Matrix ι ι ℝ) : dexp (S * D * S') (S * W * S') = S * dexp D W * S' := by
  have hS : IsUnit S := ⟨⟨S, S', h1, h2⟩, rfl⟩
  have hinv : S⁻¹ = S' := Matrix.inv_eq_right_inv h1
  have e : (fun s : ℝ => NormedSpace.exp (S * D * S' + s • (S * W * S'))) =
      fun s => S * NormedSpace.exp (D + s • W) * S' := by
    funext s
    have : S * D * S' + s • (S * W * S') = S * (D + s • W) * S⁻¹ := by
      rw [hinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [this, Matrix.exp_conj _ _ hS, hinv]
  have h3 : HasDerivAt (fun s : ℝ => S * NormedSpace.exp (D + s • W) * S') (S * dexp D W * S') 0 :=
    HasDerivAt.mul_const (HasDerivAt.const_mul S (hasDerivAt_exp_line D W)) S'
  exact HasDerivAt.unique (hasDerivAt_exp_line (S * D * S') (S * W * S')) (e ▸ h3)

noncomputable def transposeCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap

omit [DecidableEq ι] in
theorem transposeCLM_apply (A : Matrix ι ι ℝ) : transposeCLM A = Aᵀ := rfl

theorem dexp_transpose (A W : Matrix ι ι ℝ) : dexp Aᵀ Wᵀ = (dexp A W)ᵀ := by
  have e : (fun s : ℝ => NormedSpace.exp (Aᵀ + s • Wᵀ)) =
      fun s => transposeCLM (NormedSpace.exp (A + s • W)) := by
    funext s
    rw [transposeCLM_apply, ← Matrix.exp_transpose, Matrix.transpose_add, Matrix.transpose_smul]
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) transposeCLM.hasFDerivAt (hasDerivAt_exp_line A W)
  exact HasDerivAt.unique (hasDerivAt_exp_line Aᵀ Wᵀ) (e ▸ h3)

theorem dexp_symm {A W : Matrix ι ι ℝ} (hA : Aᵀ = A) (hW : Wᵀ = W) :
    (dexp A W)ᵀ = dexp A W := by
  rw [← dexp_transpose, hA, hW]

theorem dexp_commutator (D W : Matrix ι ι ℝ) :
    D * dexp D W - dexp D W * D = NormedSpace.exp D * W - W * NormedSpace.exp D := by
  have e : (fun s : ℝ => (D + s • W) * NormedSpace.exp (D + s • W)) =
      fun s => NormedSpace.exp (D + s • W) * (D + s • W) :=
    funext fun s => ((Commute.refl (D + s • W)).exp_right).eq
  have h1 : HasDerivAt (fun s : ℝ => (D + s • W) * NormedSpace.exp (D + s • W))
      (W * NormedSpace.exp (D + (0 : ℝ) • W) + (D + (0 : ℝ) • W) * dexp D W) 0 :=
    HasDerivAt.mul (hasDerivAt_line D W) (hasDerivAt_exp_line D W)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (D + s • W) * (D + s • W))
      (dexp D W * (D + (0 : ℝ) • W) + NormedSpace.exp (D + (0 : ℝ) • W) * W) 0 :=
    HasDerivAt.mul (hasDerivAt_exp_line D W) (hasDerivAt_line D W)
  simp only [zero_smul, add_zero] at h1 h2
  have h := HasDerivAt.unique h1 (e ▸ h2)
  rw [sub_eq_sub_iff_add_eq_add, add_comm (D * dexp D W), h, add_comm]

noncomputable def dd (a b : ℝ) : ℝ :=
  if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b)

theorem exp_diagonal_real (μ : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal μ) = Matrix.diagonal fun i => Real.exp (μ i) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem diagonal_conj_single (s : ι → ℝ) (i j : ι) :
    Matrix.diagonal s * Matrix.single i j (1 : ℝ) * Matrix.diagonal (fun k => (s k)⁻¹) =
      (s i * (s j)⁻¹) • Matrix.single i j (1 : ℝ) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.single_apply_same]
  · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]

theorem dexp_diagonal_single_entry_eq_zero (μ : ι → ℝ) {i j k l : ι} (hij : i ≠ j)
    (hkl : ¬(k = i ∧ l = j)) : dexp (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ)) k l = 0 := by
  have key : ∀ s : ι → ℝ, (∀ m, s m ≠ 0) →
      s i * (s j)⁻¹ * dexp (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ)) k l =
        s k * dexp (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ)) k l * (s l)⁻¹ := by
    intro s hs
    have hS1 : Matrix.diagonal s * Matrix.diagonal (fun m => (s m)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext m
      exact mul_inv_cancel₀ (hs m)
    have hS2 : Matrix.diagonal (fun m => (s m)⁻¹) * Matrix.diagonal s = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext m
      exact inv_mul_cancel₀ (hs m)
    have hD : Matrix.diagonal s * Matrix.diagonal μ * Matrix.diagonal (fun m => (s m)⁻¹) =
        Matrix.diagonal μ := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext m
      field_simp [hs m]
    have := dexp_conj hS1 hS2 (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ))
    rw [hD, diagonal_conj_single s, map_smul] at this
    have := congrFun (congrFun this k) l
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    exact this
  by_cases hki : k = i
  · subst hki
    have hlj : l ≠ j := fun h => hkl ⟨rfl, h⟩
    have h := key (fun m => if m = j then 2 else 1) (fun m => by split_ifs <;> norm_num)
    norm_num [hij, hlj] at h
    linarith
  · have h := key (fun m => if m = i then 2 else 1) (fun m => by split_ifs <;> norm_num)
    by_cases hli : l = i
    · subst hli
      norm_num [Ne.symm hij, hki] at h
      linarith
    · norm_num [Ne.symm hij, hki, hli] at h
      linarith

theorem dexp_diagonal_single (μ : ι → ℝ) (i j : ι) :
    dexp (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ)) = Matrix.single i j (dd (μ i) (μ j)) := by
  by_cases hμ : μ i = μ j
  · have hc : Commute (Matrix.diagonal μ) (Matrix.single i j (1 : ℝ)) := by
      ext k l
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h
        rw [hμ, mul_comm]
      · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]
    rw [dexp_of_commute hc, exp_diagonal_real]
    ext k l
    rw [Matrix.diagonal_mul]
    by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp [dd, hμ]
    · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]
  · have hij : i ≠ j := fun h => hμ (h ▸ rfl)
    have hcomm := congrFun (congrFun (dexp_commutator (Matrix.diagonal μ)
      (Matrix.single i j (1 : ℝ))) i) j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      exp_diagonal_real, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.single_apply_same] at hcomm
    ext k l
    by_cases h : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.single_apply_same, dd, hμ, ↓reduceIte]
      have hne : μ k - μ l ≠ 0 := sub_ne_zero.mpr hμ
      field_simp
      linarith
    · rw [dexp_diagonal_single_entry_eq_zero μ hij h,
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

theorem dexp_diagonal (μ : ι → ℝ) (W : Matrix ι ι ℝ) :
    dexp (Matrix.diagonal μ) W = Matrix.of fun k l => dd (μ k) (μ l) * W k l := by
  have hW : W = ∑ i, ∑ j, W i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single W]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hR : (Matrix.of fun k l => dd (μ k) (μ l) * W k l) =
      ∑ i, ∑ j, W i j • Matrix.single i j (dd (μ i) (μ j)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun k l => dd (μ k) (μ l) * W k l)]
    simp only [Matrix.of_apply, Matrix.smul_single, smul_eq_mul, mul_comm]
  rw [hR]
  conv_lhs => rw [hW]
  simp only [map_sum, map_smul, dexp_diagonal_single]

end Bost.Lafforgue.Geometry

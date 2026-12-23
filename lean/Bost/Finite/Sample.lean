module

public import Bost.LocallyCompact.HaarSampledRelations
public import Bost.Projection.Grading

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

local notation "I" => Set.Icc (0:ℝ) 1

section Parity

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [NormedRing D]

def parityProj (par : ι → ZMod 2) (k : ZMod 2) : Matrix ι ι D :=
  Matrix.diagonal fun i => if par i = k then 1 else 0

theorem parityProj_mul (par : ι → ZMod 2) (k l : ZMod 2) :
    parityProj (D := D) par k * parityProj par l = if k = l then parityProj par k else 0 := by
  ext i j
  simp only [parityProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

omit [Fintype ι] in
theorem parityProj_add (par : ι → ZMod 2) :
    parityProj (D := D) par 0 + parityProj par 1 = 1 := by
  unfold parityProj
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext i
  rcases zmod2_cases (par i) with h | h <;> simp [h]

theorem norm_parityProj_le (hOne : ‖(1:D)‖ ≤ 1) (par : ι → ZMod 2) (k : ZMod 2) :
    ‖parityProj (D := D) par k‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · simp only [parityProj, Matrix.diagonal_apply_eq]
    split_ifs
    · exact hOne
    · simp
  · intro j _ hj
    simp [parityProj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

theorem parityProj_grading (hOne : ‖(1:D)‖ ≤ 1) (par : ι → ZMod 2) (c : Proj.Scale) :
    Proj.Grading c (parityProj (D := D) par 0) (parityProj par 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, parityProj_add par⟩
  · simpa [Proj.Scale.Size] using norm_parityProj_le hOne par 0
  · simpa [Proj.Scale.Size] using norm_parityProj_le hOne par 1
  · simpa using parityProj_mul (D := D) par 0 0
  · simpa using parityProj_mul (D := D) par 1 1
  · simpa using parityProj_mul (D := D) par 0 1
  · simpa using parityProj_mul (D := D) par 1 0

theorem parityProj_mul_apply {κ : Type*} (par : ι → ZMod 2) (k : ZMod 2) (M : Matrix ι κ D)
    (i : ι) (j : κ) :
    ((parityProj par k : Matrix ι ι D) * M) i j = if par i = k then M i j else 0 := by
  simp only [parityProj, Matrix.diagonal_mul]; split_ifs <;> simp

theorem mul_parityProj_apply {κ : Type*} [Fintype κ] (par : ι → ZMod 2) (k : ZMod 2)
    (M : Matrix κ ι D) (i : κ) (j : ι) :
    (M * (parityProj par k : Matrix ι ι D)) i j = if par j = k then M i j else 0 := by
  simp only [parityProj, Matrix.mul_diagonal]; split_ifs <;> simp

theorem graded_of_entries (par : ι → ZMod 2) (r s : Matrix ι ι D)
    (hr : ∀ i j, par i ≠ par j → r i j = 0) (hs : ∀ i j, par i = par j → s i j = 0) :
    Proj.Graded (parityProj par 0) (parityProj par 1) r s := by
  have key : ∀ (a b : ZMod 2), a ≠ b → (a = 0 ↔ b = 1) := by decide
  have key' : ∀ (a b : ZMod 2), a ≠ b → (a = 1 ↔ b = 0) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (parityProj par 0 : Matrix ι ι D) * r = r * parityProj par 0
    ext i j
    rw [parityProj_mul_apply, mul_parityProj_apply]
    by_cases h : par i = par j
    · rw [h]
    · rw [hr i j h]; simp
  · change (parityProj par 1 : Matrix ι ι D) * r = r * parityProj par 1
    ext i j
    rw [parityProj_mul_apply, mul_parityProj_apply]
    by_cases h : par i = par j
    · rw [h]
    · rw [hr i j h]; simp
  · ext i j
    rw [parityProj_mul_apply, mul_parityProj_apply]
    by_cases h : par i = par j
    · rw [hs i j h]; simp
    · rw [if_congr (key _ _ h) rfl rfl]
  · ext i j
    rw [parityProj_mul_apply, mul_parityProj_apply]
    by_cases h : par i = par j
    · rw [hs i j h]; simp
    · rw [if_congr (key' _ _ h) rfl rfl]

end Parity

section Sampling

variable {ι X D : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem cellSample_graded {M : ℝ≥0} (R S : BoundedRows X D M) (C : ι → Set X)
    (hC : ∀ i, MeasurableSet (C i)) (x : ι → X) (par : X → ZMod 2)
    (hpar : ∀ j, ∀ y ∈ C j, par y = par (x j))
    (hR : ∀ y A, MeasurableSet A → (∀ y' ∈ A, par y' ≠ par y) → R.rows y A = 0)
    (hS : ∀ y A, MeasurableSet A → (∀ y' ∈ A, par y' = par y) → S.rows y A = 0) :
    Proj.Graded (parityProj (par ∘ x) 0) (parityProj (par ∘ x) 1)
      (cellSample C x R.rows) (cellSample C x S.rows) := by
  refine graded_of_entries _ _ _ (fun i j h => ?_) (fun i j h => ?_)
  · exact hR (x i) (C j) (hC j) fun y hy => by
      rw [hpar j y hy]; exact fun h' => h h'.symm
  · exact hS (x i) (C j) (hC j) fun y hy => by
      rw [hpar j y hy]; exact h.symm

structure CellPartition (X : Type*) [MeasurableSpace X] (E : Set X) (ι : Type*) where
  C : ι → Set X
  x : ι → X
  meas : ∀ i, MeasurableSet (C i)
  disj : Pairwise (Disjoint on C)
  cover : (⋃ i, C i) = E
  mem : ∀ i, x i ∈ C i

theorem exists_sampled {M ε δ : ℝ≥0} (R S : I → BoundedRows X D M) {E : Set X}
    (hE : MeasurableSet E) (P : CellPartition X E ι) (par : X → ZMod 2)
    (hpar : ∀ j, ∀ y ∈ P.C j, par y = par (P.x j))
    (hgR : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' ≠ par y) → (R t).rows y A = 0)
    (hgS : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' = par y) → (S t).rows y A = 0)
    (hcomm : ∀ t y, ((R t).comp (S t)).rows y = ((S t).comp (R t)).rows y)
    (hsq : ∀ t y, ((S t).comp (S t)).rows y =
      ((R t).comp (R t)).rows y-(((R t).comp (R t)).comp (R t)).rows y)
    (htR : ∀ t y, ((R t).rows y).variation Eᶜ ≤ ε) (htS : ∀ t y, ((S t).rows y).variation Eᶜ ≤ ε)
    (hoR : ∀ t j, ∀ y ∈ P.C j, ((R t).rows y-(R t).rows (P.x j)).variation univ ≤ δ)
    (hoS : ∀ t j, ∀ y ∈ P.C j, ((S t).rows y-(S t).rows (P.x j)).variation univ ≤ δ)
    (hcR : ∀ i, Continuous fun t => (R t).toFiniteVariation (P.x i))
    (hcS : ∀ i, Continuous fun t => (S t).toFiniteVariation (P.x i)) :
    ∃ r s : C(I, Matrix ι ι D),
      (∀ t, r t = cellSample P.C P.x (R t).rows) ∧ (∀ t, s t = cellSample P.C P.x (S t).rows) ∧
      (∀ t, Proj.Graded (parityProj (par ∘ P.x) 0) (parityProj (par ∘ P.x) 1) (r t) (s t)) ∧
      (∀ t, ‖r t‖ ≤ M) ∧ (∀ t, ‖s t‖ ≤ M) ∧
      (∀ t, ‖r t*s t-s t*r t‖ ≤ ((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)) ∧
      (∀ t, ‖s t^2-(r t^2-r t^3)‖ ≤
        ((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ)) := by
  refine ⟨⟨fun t => cellSample P.C P.x (R t).rows, continuous_cellSample R P.C P.x hcR⟩,
    ⟨fun t => cellSample P.C P.x (S t).rows, continuous_cellSample S P.C P.x hcS⟩,
    fun _ => rfl, fun _ => rfl, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact cellSample_graded (R t) (S t) P.C P.meas P.x par hpar (hgR t) (hgS t)
  · exact norm_cellSample_le P.C P.meas P.disj P.x _ fun i => (R t).mass _
  · exact norm_cellSample_le P.C P.meas P.disj P.x _ fun i => (S t).mass _
  · exact (norm_cellSample_compressedRelations (R t) (S t) hE P.C P.meas P.disj P.cover P.x
      (htR t) (htS t) (hcomm t) (hsq t) (hoR t) (hoS t)).1
  · exact (norm_cellSample_compressedRelations (R t) (S t) hE P.C P.meas P.disj P.cover P.x
      (htR t) (htS t) (hcomm t) (hsq t) (hoR t) (hoS t)).2

end Sampling

section Start

variable {ι X D : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

theorem rect_norm_le {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    {M : Matrix m n R} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) : ‖M‖ ≤ C := by
  lift C to ℝ≥0 using hC
  have h' : ‖M‖₊ ≤ C := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.1 ?_
    simpa only [NNReal.coe_sum, coe_nnnorm] using h i
  exact_mod_cast h'

theorem integral_row_indicator_const (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    {E : Set X} (hE : MeasurableSet E) (c : D) :
    (∫ᵛ x, E.indicator (fun _ => c) x ∂[rowMul; μ]) = μ E*c := by
  rw [VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _ hE (measure_ne_top _ _) _]
  rfl

def startJ (w : X → ℝ) (x : ι → X) : Matrix ι Unit D := fun i _ => w (x i) • (1:D)

def startC (i0 : ι) : Matrix Unit ι D := fun _ j => if j = i0 then 1 else 0

def unitMatrix (p : D) : Matrix Unit Unit D := fun _ _ => p

omit [DecidableEq ι] [MeasurableSpace X] [CompleteSpace D] in
theorem norm_startJ_le (hOne : ‖(1:D)‖ ≤ 1) (w : X → ℝ) (x : ι → X)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ 1) : ‖(startJ w x : Matrix ι Unit D)‖ ≤ 1 := by
  refine rect_norm_le zero_le_one fun i => ?_
  simp only [startJ, Finset.univ_unique, Finset.sum_singleton]
  refine (norm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
  nlinarith [hw0 (x i), hw1 (x i), norm_nonneg (1:D)]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem norm_startC_le (hOne : ‖(1:D)‖ ≤ 1) (i0 : ι) : ‖(startC i0 : Matrix Unit ι D)‖ ≤ 1 := by
  refine rect_norm_le zero_le_one fun _ => ?_
  rw [Finset.sum_eq_single i0]
  · simpa [startC] using hOne
  · intro j _ hj; simp [startC, hj]
  · simp

theorem start_structure {M : ℝ≥0} (R0 S0 : BoundedRows X D M) {E : Set X}
    (P : CellPartition X E ι) (par : X → ZMod 2) (w : X → ℝ) (hwm : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ 1) (hwc : ∀ j, ∀ y ∈ P.C j, w y = w (P.x j))
    (hwpar : ∀ y, w y ≠ 0 → par y = 0) (i0 : ι) (hwo : w (P.x i0) = 1) (hpo : par (P.x i0) = 0)
    (β : VectorMeasure X D) (hR0 : ∀ y, R0.rows y = w y • β) (hS0 : ∀ y, S0.rows y = 0)
    (p : D) (hpβ : ∀ A, p*β A = β A) (hint : ∫ᵛ y, w y • (1:D) ∂[rowMul; β] = p)
    (hOne : ‖(1:D)‖ ≤ 1) :
    cellSample P.C P.x S0.rows = 0 ∧
      startC (D := D) i0 * startJ (D := D) w P.x = (1 : Matrix Unit Unit D) ∧
      cellSample P.C P.x R0.rows = startJ (D := D) w P.x * (startC (D := D) i0 * cellSample P.C P.x R0.rows) ∧
      unitMatrix p * (startC (D := D) i0 * cellSample P.C P.x R0.rows) = startC (D := D) i0 * cellSample P.C P.x R0.rows ∧
      ‖(startC (D := D) i0 * cellSample P.C P.x R0.rows)*startJ (D := D) w P.x-unitMatrix p‖ ≤ (β.variation Eᶜ).toReal ∧
      ‖startJ (D := D) w P.x‖ ≤ 1 ∧ ‖startC (D := D) i0‖ ≤ 1 ∧
      parityProj (D := D) (par ∘ P.x) 0 * startJ (D := D) w P.x = startJ (D := D) w P.x ∧
      startC (D := D) i0 * parityProj (D := D) (par ∘ P.x) 1 = (0 : Matrix Unit ι D) := by
  classical
  have hβo : R0.rows (P.x i0) = β := by rw [hR0, hwo, one_smul]
  have : IsFiniteMeasure β.variation := ⟨by rw [← hβo]; exact (R0.mass _).trans_lt ENNReal.coe_lt_top⟩
  have hB : startC (D := D) i0 * cellSample P.C P.x R0.rows = Matrix.of fun _ j => β (P.C j) := by
    ext u j
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [startC, cellSample, hβo]
    · intro k _ hk; simp [startC, hk]
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_, norm_startJ_le hOne w P.x hw0 hw1, norm_startC_le hOne i0, ?_, ?_⟩
  · ext i j
    simp [cellSample, hS0]
  · ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [startC, startJ, hwo]
    · intro k _ hk; simp [startC, hk]
    · simp
  · rw [hB]
    ext i j
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [cellSample, Matrix.of_apply, startJ, hR0, smul_mul_assoc, one_mul]
    rfl
  · rw [hB]
    ext u j
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [unitMatrix, Matrix.of_apply]
    exact hpβ _
  · rw [hB]
    have hcellE : ∀ j, P.C j ⊆ E := fun j => by
      have h := subset_iUnion P.C j
      rwa [P.cover] at h
    have hEm : MeasurableSet E := by
      have h := MeasurableSet.iUnion P.meas
      rwa [P.cover] at h
    let g : X → D := fun y => w y • (1:D)
    have hgm : StronglyMeasurable g := hwm.stronglyMeasurable.smul_const (1:D)
    have hgb : ∀ y, ‖g y‖ ≤ 1 := fun y => by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
      nlinarith [hw0 y, hw1 y, norm_nonneg (1:D)]
    have hgi : β.Integrable g :=
      (integrable_const (1:ℝ)).mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall hgb)
    have hdec : g = fun y => (∑ j, (P.C j).indicator (fun _ => w (P.x j) • (1:D)) y) +
        Eᶜ.indicator g y := by
      funext y
      by_cases hy : y ∈ E
      · obtain ⟨j, hj⟩ : ∃ j, y ∈ P.C j := by rw [← P.cover] at hy; simpa using hy
        rw [Finset.sum_eq_single j, indicator_of_mem hj, indicator_of_notMem (by simpa using hy),
          add_zero, ← hwc j y hj]
        · intro k _ hk
          exact indicator_of_notMem (fun hk' => (P.disj hk).le_bot ⟨hk', hj⟩) _
        · simp
      · rw [Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => hy (hcellE j h)) _,
          zero_add, indicator_of_mem (by simpa using hy)]
    have hint' : ∫ᵛ y, g y ∂[rowMul; β] =
        (∑ j, β (P.C j)*(w (P.x j) • (1:D))) + ∫ᵛ y, Eᶜ.indicator g y ∂[rowMul; β] := by
      conv_lhs => rw [hdec]
      rw [VectorMeasure.integral_fun_add, VectorMeasure.integral_finsetSum]
      · congr 1
        exact Finset.sum_congr rfl fun j _ => integral_row_indicator_const β (P.meas j) _
      · exact fun j _ => (integrable_const _).indicator (P.meas j)
      · exact VectorMeasure.Integrable.fun_finsetSum _ fun j _ =>
          (integrable_const _).indicator (P.meas j)
      · exact hgi.indicator hEm.compl
    have hdiff : (Matrix.of fun _ j => β (P.C j) : Matrix Unit ι D) * startJ (D := D) w P.x -
        unitMatrix p = unitMatrix (-(∫ᵛ y, Eᶜ.indicator g y ∂[rowMul; β])) := by
      ext u v
      rw [Matrix.sub_apply, Matrix.mul_apply]
      simp only [unitMatrix, Matrix.of_apply, startJ]
      rw [← hint, hint']
      abel
    rw [hdiff]
    refine rect_norm_le ENNReal.toReal_nonneg fun _ => ?_
    simp only [unitMatrix, Finset.univ_unique, Finset.sum_singleton, norm_neg]
    refine (VectorMeasure.norm_integral_le_integral_norm).trans ?_
    refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) norm_rowMul_le).trans ?_
    calc ∫ y, ‖Eᶜ.indicator g y‖ ∂β.variation ≤ ∫ y, Eᶜ.indicator (fun _ => (1:ℝ)) y ∂β.variation := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_const _).indicator hEm.compl) (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Eᶜ
          · simp [indicator_of_mem hy, hgb y]
          · simp [indicator_of_notMem hy]
      _ = (β.variation Eᶜ).toReal := by
          rw [MeasureTheory.integral_indicator_const _ hEm.compl, smul_eq_mul, mul_one]
          rfl
  · ext i u
    simp only [parityProj, Matrix.diagonal_mul]
    by_cases h : par (P.x i) = 0
    · simp [h]
    · simp only [Function.comp_apply, h, ite_false]
      have : w (P.x i) = 0 := by
        by_contra hw; exact h (hwpar _ hw)
      simp [startJ, this]
  · ext u j
    simp only [parityProj, Matrix.mul_diagonal, Matrix.zero_apply]
    split_ifs with h
    · have hj : j ≠ i0 := by
        rintro rfl
        rw [Function.comp_apply, hpo] at h
        exact zero_ne_one h
      simp [startC, hj]
    · exact mul_zero _

end Start

end Bost.Finite

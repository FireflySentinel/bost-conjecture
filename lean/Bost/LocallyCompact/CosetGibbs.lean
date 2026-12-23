module

public import Bost.LocallyCompact.CosetEntropy
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace Bost.LocallyCompact

variable {I : Type*} [Fintype I]

def gibbsRaw (Λ c : ℝ) (f E : I → ℝ) : Unit ⊕ I → ℝ
  | .inl _ => 1
  | .inr i => (f i)^2 * Real.exp (Λ*(E i-c))

def gibbsNormalizer (Λ c : ℝ) (f E : I → ℝ) : ℝ := ∑ i, gibbsRaw Λ c f E i

theorem gibbsNormalizer_pos (Λ c : ℝ) (f E : I → ℝ) :
    0 < gibbsNormalizer Λ c f E := by
  unfold gibbsNormalizer
  rw [Fintype.sum_sum_type]
  simp only [gibbsRaw, Fintype.sum_unique]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))

def gibbsProbability (Λ c : ℝ) (f E : I → ℝ) (i : Unit ⊕ I) : ℝ :=
  gibbsRaw Λ c f E i/gibbsNormalizer Λ c f E

theorem gibbsProbability_mem (Λ c : ℝ) (f E : I → ℝ) :
    gibbsProbability Λ c f E ∈ probabilityWeights (Unit ⊕ I) := by
  refine ⟨fun i => div_nonneg ?_ (gibbsNormalizer_pos Λ c f E).le, ?_⟩
  · cases i with
    | inl _ => exact zero_le_one
    | inr _ => exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  · simp only [gibbsProbability,← Finset.sum_div]
    exact div_self (gibbsNormalizer_pos Λ c f E).ne'

theorem gibbs_moment_lower {Λ : ℝ} (hΛ : 0 < Λ) (c : ℝ) (f E : I → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    (Real.log (gibbsNormalizer Λ c f E)-Real.log (Fintype.card (Unit ⊕ I))) / Λ ≤
      ∑ i, gibbsProbability Λ c f E (Sum.inr i) * (E i-c) := by
  let Z := gibbsNormalizer Λ c f E
  let W := gibbsProbability Λ c f E
  have hZ : 0 < Z := gibbsNormalizer_pos Λ c f E
  have hP := gibbsProbability_mem Λ c f E
  let cost : Unit ⊕ I → ℝ := Sum.elim (fun _ => 0) (fun i => E i-c)
  have hterm (i : Unit ⊕ I) : W i * Real.log (W i) ≤ W i * (Λ*cost i - Real.log Z) := by
    by_cases hi : W i = 0
    · simp [hi]
    have hp : 0 < W i := lt_of_le_of_ne (hP.1 i) (Ne.symm hi)
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [← Real.log_exp (Λ*cost i), ← Real.log_div (Real.exp_pos _).ne' hZ.ne']
    apply Real.log_le_log hp
    apply div_le_div_of_nonneg_right _ hZ.le
    cases i with
    | inl i => simp [gibbsRaw,cost]
    | inr i =>
      change (f i)^2*Real.exp (Λ*(E i-c)) ≤ Real.exp (Λ*(E i-c))
      have hs : (f i)^2 ≤ 1 := by nlinarith [mul_nonneg (hf0 i) (sub_nonneg.mpr (hf1 i))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  change negativeEntropy W ≤ _ at hs
  have hC : (∑ i, W i * (Λ*cost i-Real.log Z)) =
      Λ*(∑ i, W (.inr i)*(E i-c))-Real.log Z := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (W _), ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ i, W i) = 1 from hP.2, one_mul]
    rw [Fintype.sum_sum_type]
    simp only [cost, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hC] at hs
  have hlog := (negativeEntropy_bounds hP).1
  apply (div_le_iff₀ hΛ).mpr
  change Real.log Z - Real.log (Fintype.card (Unit ⊕ I)) ≤ _
  linarith

theorem log_gibbsNormalizer_ge (Λ c : ℝ) (f E : I → ℝ) (i : I) (hi : f i = 1) :
    Λ*(E i-c) ≤ Real.log (gibbsNormalizer Λ c f E) := by
  rw [← Real.log_exp (Λ*(E i-c))]
  apply Real.log_le_log (Real.exp_pos _)
  have hh : Real.exp (Λ*(E i-c)) = gibbsRaw Λ c f E (Sum.inr i) := by simp [gibbsRaw,hi]
  rw [hh]
  exact Finset.single_le_sum (fun j _ => by
    cases j with
    | inl _ => exact zero_le_one
    | inr _ => exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (Finset.mem_univ _)

def scoreCutoff (a b s : ℝ) : ℝ := Real.smoothTransition ((s-a)/(b-a))

theorem scoreCutoff_nonneg (a b s : ℝ) : 0 ≤ scoreCutoff a b s := Real.smoothTransition.nonneg _

theorem scoreCutoff_le_one (a b s : ℝ) : scoreCutoff a b s ≤ 1 := Real.smoothTransition.le_one _

theorem scoreCutoff_eq_zero {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : scoreCutoff a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr hab.le))

theorem scoreCutoff_eq_one {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : scoreCutoff a b s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))

theorem gibbsNormalizer_ge_one (Λ c : ℝ) (f E : I → ℝ) :
    1 ≤ gibbsNormalizer Λ c f E := by
  unfold gibbsNormalizer
  rw [Fintype.sum_sum_type]
  simp only [gibbsRaw,Fintype.sum_unique]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))

theorem upper_gibbs_moment {Λ : ℝ} (hΛ : 0 < Λ) (E : I → ℝ)
    {q : ℝ} (hmax : ∃ i, E i = q) :
    max 0 (q-0.80)-Real.log (Fintype.card (Unit ⊕ I))/Λ ≤
      ∑ i, gibbsProbability Λ 0.80 (scoreCutoff 0.70 0.75 ∘ E) E (.inr i)*(E i-0.80) := by
  let f := scoreCutoff 0.70 0.75 ∘ E
  have hlog : Λ * max 0 (q-0.80) ≤ Real.log (gibbsNormalizer Λ 0.80 f E) := by
    by_cases hq : q ≤ 0.80
    · rw [max_eq_left (sub_nonpos.mpr hq),mul_zero]
      exact Real.log_nonneg (gibbsNormalizer_ge_one Λ 0.80 f E)
    · obtain ⟨i,hi⟩ := hmax
      rw [max_eq_right (by linarith)]
      simpa only [hi] using log_gibbsNormalizer_ge Λ 0.80 f E i
        (scoreCutoff_eq_one (by norm_num) (by rw [hi]; linarith) : f i = 1)
  have hh := gibbs_moment_lower hΛ 0.80 f E (fun i => scoreCutoff_nonneg _ _ _)
    (fun i => scoreCutoff_le_one _ _ _)
  refine le_trans ?_ hh
  rw [le_div_iff₀ hΛ,sub_mul,div_mul_cancel₀ _ hΛ.ne']
  linarith

theorem lower_gibbs_mass {Λ : ℝ} (hΛ : 0 < Λ) (E : I → ℝ) {i : I} (hi : 0.70 < E i) :
    1-Real.exp (-(0.05*Λ)) ≤ ∑ y, gibbsProbability Λ 0.65 (scoreCutoff 0.55 0.60 ∘ E) E (.inr y) := by
  let f := scoreCutoff 0.55 0.60 ∘ E
  let Z := gibbsNormalizer Λ 0.65 f E
  let W := gibbsProbability Λ 0.65 f E
  have hfit : f i = 1 := scoreCutoff_eq_one (by norm_num) (by linarith)
  have hlog := log_gibbsNormalizer_ge Λ 0.65 f E i hfit
  have hZ : 0 < Z := gibbsNormalizer_pos Λ 0.65 f E
  have hz : Real.exp (0.05*Λ) ≤ Z := by
    rw [← Real.exp_log hZ]
    apply Real.exp_le_exp.mpr
    calc
      _ = Λ*0.05 := mul_comm _ _
      _ ≤ Λ*(E i-0.65) := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      _ ≤ Real.log Z := hlog
  have hmass : ∑ y, W (.inr y) = 1 - 1/Z := by
    have hp : ∑ y, W y = 1 := (gibbsProbability_mem Λ 0.65 f E).2
    rw [Fintype.sum_sum_type] at hp
    have he : (∑ x : Unit, W (.inl x)) = 1/Z := by simp [W,Z,gibbsProbability,gibbsRaw]
    rw [he] at hp
    linarith
  change _ ≤ ∑ y, W (.inr y)
  rw [hmass, Real.exp_neg, ← one_div (Real.exp _)]
  exact sub_le_sub_left (one_div_le_one_div_of_le (Real.exp_pos _) hz) 1

theorem gibbs_centre_mass_le_one (Λ c : ℝ) (f E : I → ℝ) :
    (∑ i, gibbsProbability Λ c f E (.inr i)) ≤ 1 := by
  let W := gibbsProbability Λ c f E
  have h := gibbsProbability_mem Λ c f E
  have hs : ∑ i, W i = 1 := h.2
  rw [Fintype.sum_sum_type] at hs
  have hn : 0 ≤ ∑ i : Unit, W (.inl i) := Finset.sum_nonneg fun i _ => h.1 _
  change ∑ i, W (.inr i) ≤ 1
  linarith

theorem scoreCutoff_gibbs_pos {a b Λ c : ℝ} (hab : a < b) (E : I → ℝ) (i : I)
    (h : 0 < gibbsProbability Λ c (scoreCutoff a b ∘ E) E (.inr i)) : a < E i := by
  by_contra! he
  have hz : scoreCutoff a b (E i) = 0 := scoreCutoff_eq_zero hab he
  simp [gibbsProbability,gibbsRaw,hz] at h

end Bost.LocallyCompact

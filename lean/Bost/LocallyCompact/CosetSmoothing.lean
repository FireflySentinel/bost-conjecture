module

public import Bost.LocallyCompact.CosetCentre
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace Bost.LocallyCompact

variable {L J : Type*} [Fintype L] [Fintype J]

def stepChart (b : J → ℝ) (jump : L → J → ℝ) (v : L → ℝ) (s : ℝ) : J → ℝ := by
  classical
  exact fun j => b j + ∑ i, if v i ≤ s then jump i j else 0

def smoothedChart (K : ℝ → ℝ) (b : J → ℝ) (jump : L → J → ℝ)
    (v : L → ℝ) (u : ℝ) : J → ℝ :=
  fun j => ∫ s, K s * stepChart b jump v (u-s) j

omit [Fintype J] in
theorem smoothedChart_eq (K : ℝ → ℝ) (hK : Integrable K)
    (b : J → ℝ) (jump : L → J → ℝ) (v : L → ℝ) (u : ℝ) (j : J) :
    smoothedChart K b jump v u j =
      (∫ s, K s) * b j + ∑ i, (∫ s in Iic (u-v i), K s) * jump i j := by
  have he (i : L) : (fun s => K s * (if v i ≤ u-s then jump i j else 0)) =
      (Iic (u-v i)).indicator (fun s => K s * jump i j) := by
    funext s
    by_cases hs : s ≤ u-v i
    · simp [hs, show v i ≤ u-s by linarith]
    · simp [hs, show ¬ v i ≤ u-s by linarith]
  have hI (i : L) : Integrable (fun s => K s * (if v i ≤ u-s then jump i j else 0)) := by
    rw [he]
    exact (hK.mul_const _).indicator measurableSet_Iic
  classical
  simp only [smoothedChart, stepChart, mul_add, Finset.mul_sum]
  rw [integral_add (hK.mul_const _) (integrable_finsetSum _ fun i _ => hI i), integral_mul_const,
    integral_finsetSum _ (fun i _ => hI i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he, integral_indicator measurableSet_Iic, integral_mul_const]

private theorem setIntegral_Iic_eq_intervalIntegral (K : ℝ → ℝ) (hK : Integrable K)
    (a : ℝ) (ha : ∀ s ≤ a, K s = 0) (x : ℝ) :
    (∫ s in Iic x, K s) = ∫ s in a..x, K s := by
  by_cases hx : a ≤ x
  · rw [intervalIntegral.integral_of_le hx]
    have he : Iic a ∪ Ioc a x = Iic x := by
      ext s
      simp only [mem_union,mem_Iic,mem_Ioc]
      constructor
      · rintro (h | h)
        · exact h.trans hx
        · exact h.2
      · intro hs
        by_cases h : s ≤ a
        · exact Or.inl h
        · exact Or.inr ⟨lt_of_not_ge h,hs⟩
    rw [← he, setIntegral_union (by
      rw [Set.disjoint_left]
      exact fun _ h₁ h₂ => not_lt_of_ge h₁ h₂.1) measurableSet_Ioc hK.integrableOn hK.integrableOn]
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Iic a) (fun s hs => ha s hs),zero_add]
  · rw [intervalIntegral.integral_of_ge (le_of_not_ge hx)]
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Iic x) (fun s hs => ha s (hs.trans (le_of_not_ge hx)))]
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioc x a) (fun s hs => ha s hs.2),neg_zero]

omit [Fintype J] in
theorem hasDerivAt_smoothedChart_cut (K : ℝ → ℝ) (hK : Integrable K) (hc : Continuous K)
    (a : ℝ) (ha : ∀ s ≤ a, K s = 0) (b : J → ℝ) (jump : L → J → ℝ)
    (v : L → ℝ) (u : ℝ) (i : L) (j : J) [DecidableEq L] :
    HasDerivAt (fun x => smoothedChart K b jump (Function.update v i x) u j)
      (K (u-v i) * (-jump i j)) (v i) := by
  have h (x : ℝ) : HasDerivAt (fun z => ∫ s in a..z, K s) (K x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : HasDerivAt (fun x : ℝ => u-x) (-1) (v i) := by
    simpa using (hasDerivAt_id' (v i)).const_sub u
  have he := ((h (u-v i)).comp (v i) ht).mul_const (jump i j)
  have hform (x : ℝ) :
      smoothedChart K b jump (Function.update v i x) u j =
        (∫ s, K s)*b j +
          (∑ k ∈ Finset.univ.erase i, (∫ s in a..u-v k, K s)*jump k j) +
          (∫ s in a..u-x, K s)*jump i j := by
    rw [smoothedChart_eq K hK, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← add_assoc]
    rw [Function.update_self, setIntegral_Iic_eq_intervalIntegral K hK a ha]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), setIntegral_Iic_eq_intervalIntegral K hK a ha]
  simp_rw [hform]
  simpa only [Function.comp_def, mul_neg_one, neg_mul, mul_neg, mul_one] using he.const_add
    ((∫ s, K s)*b j + (∑ k ∈ Finset.univ.erase i, (∫ s in a..u-v k, K s)*jump k j))

def labelJump [DecidableEq J] (before after : J) : J → ℝ := Pi.single after 1 - Pi.single before 1

theorem sum_abs_labelJump_le [DecidableEq J] (before after : J) :
    (∑ j, |labelJump before after j|) ≤ 2 := by
  unfold labelJump
  refine (Finset.sum_le_sum (fun j _ => abs_sub _ _)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp [Pi.single_apply, apply_ite]
  norm_num

theorem hasDerivAt_smoothedScore_cut [DecidableEq L] [DecidableEq J] [PseudoMetricSpace J]
    (K : ℝ → ℝ) (hK : Integrable K) (hc : Continuous K)
    (a : ℝ) (ha : ∀ s ≤ a, K s = 0) (b : J → ℝ) (before after : L → J)
    (v : L → ℝ) (u : ℝ) (i : L) (y : J) {r : ℝ} (hr : 0 < r) :
    let d := K (u-v i)*(centreWindow r (before i) y-centreWindow r (after i) y)
    HasDerivAt (fun x => ∑ j,
      smoothedChart K b (fun k => labelJump (before k) (after k)) (Function.update v i x) u j *
        centreWindow r j y) d (v i) ∧
      |d| ≤ abs (K (u-v i)) * (dist (before i) (after i)/r) := by
  dsimp only
  constructor
  · have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hasDerivAt_smoothedChart_cut K hK hc a ha b (fun k => labelJump (before k) (after k)) v u i j).mul_const
        (centreWindow r j y))
    have he (j : J) : K (u-v i)* -labelJump (before i) (after i) j*centreWindow r j y =
        K (u-v i)*((Pi.single (before i) 1 : J → ℝ) j*centreWindow r j y-
          (Pi.single (after i) 1 : J → ℝ) j*centreWindow r j y) := by
      simp only [labelJump,Pi.sub_apply]
      ring
    have hsum : (∑ j, (K (u-v i) * -labelJump (before i) (after i) j) * centreWindow r j y) =
        K (u-v i)*(centreWindow r (before i) y-centreWindow r (after i) y) := by
      simp only [he, ← Finset.mul_sum,Finset.sum_sub_distrib,Pi.single_apply,ite_mul,zero_mul,one_mul]
      simp
    rwa [hsum] at hh
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((centreScore_jump_deriv hr 0 (before i) (after i) y).2) (abs_nonneg _)

end Bost.LocallyCompact

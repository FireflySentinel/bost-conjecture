module

public import Bost.LocallyCompact.CosetLayerEnergy

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace Bost.LocallyCompact

variable {L J : Type*} [Fintype L] [Fintype J] [PseudoMetricSpace J]

omit [Fintype J] in
def jumpVariation (before after : L → J) (v : L → ℝ) (δ s : ℝ) : ℝ :=
  ∑ i, (Icc (v i-δ) (v i+δ)).indicator (fun _ => dist (before i) (after i)) s

omit [Fintype J] in
theorem jumpVariation_nonneg (before after : L → J) (v : L → ℝ) (δ s : ℝ) :
    0 ≤ jumpVariation before after v δ s :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => dist_nonneg) _

theorem stepChart_score_sub_le_variation (b : J → ℝ) (before after : L → J) (v : L → ℝ)
    {r δ : ℝ} (hr : 0 < r) {s t : ℝ} (ht : |s-t| ≤ δ) (y : J) :
    let E := fun z => ∑ j, stepChart b (fun i => labelJump (before i) (after i)) v z j * centreWindow r j y
    |E s-E t| ≤ jumpVariation before after v δ s/r := by
  dsimp only
  have hscore (z : ℝ) :
      (∑ j, stepChart b (fun i => labelJump (before i) (after i)) v z j * centreWindow r j y) =
        (∑ j, b j*centreWindow r j y) + ∑ i,
          if v i ≤ z then centreWindow r (after i) y-centreWindow r (before i) y else 0 := by
    simp only [stepChart,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · simp only [labelJump,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
        Pi.single_apply,ite_mul,one_mul,zero_mul]
      simp
    · simp
  rw [hscore, hscore, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [jumpVariation,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have hnon : 0 ≤ (Icc (v i-δ) (v i+δ)).indicator (fun _ => dist (before i) (after i)) s/r :=
    div_nonneg (indicator_nonneg (fun _ _ => dist_nonneg) _) hr.le
  by_cases hs : v i ≤ s <;> by_cases ht' : v i ≤ t
  · simpa [hs,ht'] using hnon
  · have hv : s ∈ Icc (v i-δ) (v i+δ) := by
      have hh := abs_le.mp ht
      exact ⟨by linarith,by linarith [lt_of_not_ge ht']⟩
    simp only [ite_eq_left hs,ite_eq_right ht',sub_zero,indicator_of_mem hv]
    have h := (centreScore_jump_deriv hr 0 (after i) (before i) y).2
    rwa [dist_comm (after i) (before i)] at h
  · have hv : s ∈ Icc (v i-δ) (v i+δ) := by
      have hh := abs_le.mp ht
      exact ⟨by linarith [lt_of_not_ge hs],by linarith⟩
    simp only [ite_eq_right hs,ite_eq_left ht',zero_sub,abs_neg,indicator_of_mem hv]
    have h := (centreScore_jump_deriv hr 0 (after i) (before i) y).2
    rwa [dist_comm (after i) (before i)] at h
  · simpa [hs,ht'] using hnon

omit [Fintype J] in
theorem integral_jumpVariation (before after : L → J) (v : L → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (jumpVariation before after v δ) ∧
      (∫ s, jumpVariation before after v δ s) = 2*δ * ∑ i, dist (before i) (after i) := by
  have hi (i : L) : Integrable ((Icc (v i-δ) (v i+δ)).indicator
      (fun _ => dist (before i) (after i))) :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  change (∫ s, ∑ i, (Icc (v i-δ) (v i+δ)).indicator (fun _ => dist (before i) (after i)) s) = _
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ v i+δ-(v i-δ)),smul_eq_mul]
  ring

theorem one_sub_smoothedScore_le_variation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b : J → ℝ) (before after : L → J) (v : L → ℝ) (label : ℝ → J)
    (hlabel : ∀ t, stepChart b (fun i => labelJump (before i) (after i)) v t = Pi.single (label t) 1)
    {r δ : ℝ} (hr : 0 < r) (s : ℝ) (hν : ∀ᵐ z ∂ν, |z| ≤ δ) :
    let Y := fun j => ∫ z, stepChart b (fun i => labelJump (before i) (after i)) v (s-z) j ∂ν
    1-(∑ j, Y j*centreWindow r j (label s)) ≤ jumpVariation before after v δ s/r := by
  dsimp only
  let P := fun t j => stepChart b (fun i => labelJump (before i) (after i)) v t j
  let E := fun t => ∑ j, P t j * centreWindow r j (label s)
  have hP (j : J) : Integrable (fun z => P (s-z) j) ν := by
    have hterm (i : L) : Integrable (fun z : ℝ => if v i ≤ s-z then labelJump (before i) (after i) j else 0) ν := by
      have hEq : (fun z : ℝ => if v i ≤ s-z then labelJump (before i) (after i) j else 0) =
          (Iic (s-v i)).indicator (fun _ => labelJump (before i) (after i) j) := by
        ext z
        simp [le_sub_comm (a := v i),indicator_apply]
      rw [hEq]
      exact (integrable_const _).indicator measurableSet_Iic
    exact (integrable_const (b j)).add (integrable_finsetSum _ fun i _ => hterm i)
  change 1- (∑ j, (∫ z, P (s-z) j ∂ν)*centreWindow r j (label s)) ≤ _
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun j _ => (hP j).mul_const _)]
  change 1-(∫ z, E (s-z) ∂ν) ≤ _
  have hconst (a : ℝ) : (∫ _ : ℝ, a ∂ν) = a := by
    rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hE : Integrable (fun z => E (s-z)) ν := integrable_finsetSum _ fun j _ => (hP j).mul_const _
  have hEs : E s = 1 := by
    change (∑ j, P s j * centreWindow r j (label s)) = _
    rw [show P s = Pi.single (label s) 1 from hlabel s]
    simp [Pi.single_apply, ite_mul, centreWindow]
  have hpoint : ∀ᵐ z ∂ν, 1-E (s-z) ≤ jumpVariation before after v δ s/r := by
    filter_upwards [hν] with z hz
    have ht : |s-(s-z)| ≤ δ := by simpa only [sub_sub_cancel] using hz
    have hh : |E s-E (s-z)| ≤ jumpVariation before after v δ s/r :=
      stepChart_score_sub_le_variation b before after v hr ht (label s)
    rw [hEs] at hh
    exact (le_abs_self _).trans hh
  have hi := integral_mono_ae ((integrable_const (1:ℝ)).sub hE) (integrable_const _) hpoint
  simp only [Pi.sub_apply] at hi
  rwa [integral_sub (integrable_const (1:ℝ)) hE, hconst, hconst] at hi

end Bost.LocallyCompact

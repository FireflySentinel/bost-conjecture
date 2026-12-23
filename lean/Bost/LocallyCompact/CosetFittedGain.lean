module

public import Bost.LocallyCompact.CosetFittedField
public import Bost.LocallyCompact.CosetSpatialIntegral

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical

namespace Bost.LocallyCompact

open Bost.An

variable {X : Type*} [PseudoMetricSpace X]

theorem centreScore_mem_Icc (r : ℝ) {P : X →₀ ℝ} (hP : IsProb P) (y : X) :
    centreScore r P y ∈ Icc 0 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (centreWindow_nonneg r x y)
  · rw [← hP.2]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hP.1 x) (centreWindow_le_one r x y)

def fittedCentreScore {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (y z : X) : ℝ :=
  if h : y ∈ finiteScoreBall h₄ z then
    scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z) (cosetLocalFit hr Λ h₄ h₆ P z) ⟨y,h⟩
  else 0

def reconstructedCosetScore {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (y : X) : ℝ :=
  ∑ᶠ z, cosetGibbs r Λ 0.55 0.60 0.65 P z * fittedCentreScore hr Λ h₄ h₆ P y z

theorem reconstructedCosetScore_bounds {r Λ ε : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (hsmall : ε ≤ 0.70) (hstar : Real.exp (-(0.05*Λ)) ≤ ε)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hfit : ∀ z : X, (Real.log (2*Fintype.card (finiteScoreBall h₄ z)) +
      Real.log (Fintype.card (Option (finiteScoreBall h₆ z))))/Λ ≤ ε)
    (P : X →₀ ℝ) (hP : IsProb P) (y : X) :
    reconstructedCosetScore hr Λ h₄ h₆ P y ≤ centreScore r P y+ε ∧
      (cosetGibbs r Λ 0.70 0.75 0.80 P y ≠ 0 →
        centreScore r P y-2*ε ≤ reconstructedCosetScore hr Λ h₄ h₆ P y) := by
  let D := cosetGibbs r Λ 0.55 0.60 0.65 P
  let E := centreScore r P y
  have hE : E ∈ Icc 0 1 := centreScore_mem_Icc r hP y
  obtain ⟨T,hT⟩ := centreScore_finite_support hr P.support h₂
  have hraw : Function.support (cosetWeight r Λ 0.55 0.60 0.65 P) ⊆ T := by
    intro x hx
    by_contra h
    apply hx
    exact cosetWeight_zero (by norm_num) ((hT P Subset.rfl x h).trans_le (by norm_num))
  have hD (z : X) : 0 ≤ D z := cosetGibbs_nonneg ..
  have hs : Function.support D ⊆ T := fun x h => hraw (fun hz => h (by simp [D,cosetGibbs,hz]))
  have hl : Function.support (fun z => D z * fittedCentreScore hr Λ h₄ h₆ P y z) ⊆ T :=
    fun x h => hs (fun hz => h (by simp [hz]))
  have hfit' (z : X) (hz : y ∈ finiteScoreBall h₄ z) :
      |fittedCentreScore hr Λ h₄ h₆ P y z-E| ≤ ε := by
    simp only [fittedCentreScore,dite_eq_left hz]
    exact (cosetLocalFit_error hr hΛ h₄ h₆ P hP z ⟨y,hz⟩).trans (hfit z)
  have hmass : (∑ z ∈ T, D z) ≤ 1 := by
    rw [← finsum_eq_sum_of_support_subset _ hs]
    exact cosetGibbs_sum_le_one ..
  change (∑ᶠ z, D z * fittedCentreScore hr Λ h₄ h₆ P y z) ≤ E+ε ∧
    (_ → E-2*ε ≤ ∑ᶠ z, D z * fittedCentreScore hr Λ h₄ h₆ P y z)
  rw [finsum_eq_sum_of_support_subset _ hl]
  constructor
  · calc
      _ ≤ ∑ z ∈ T, D z*(E+ε) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hD z)
        by_cases hz : y ∈ finiteScoreBall h₄ z
        · linarith [(abs_le.mp (hfit' z hz)).2]
        · rw [fittedCentreScore,dite_eq_right hz]
          exact add_nonneg hE.1 hε
      _ ≤ E+ε := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (add_nonneg hE.1 hε)
  · intro hU
    have hy : 0.70 < E := cosetGibbs_positive_score (by norm_num) hU
    have hm := (sub_le_sub_left hstar 1).trans (cosetGibbs_lower_mass hΛ P T hraw y hy)
    rw [finsum_eq_sum_of_support_subset _ hs] at hm
    have hnon : 0 ≤ E-ε := by linarith
    calc
      _ ≤ (1-ε)*(E-ε) := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hE.2),sq_nonneg ε]
      _ ≤ (∑ z ∈ T, D z)*(E-ε) := mul_le_mul_of_nonneg_right hm hnon
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : D z = 0
        · simp [hz]
        · have hz' : 0.55 < centreScore r P z := cosetGibbs_positive_score (by norm_num) hz
          have hclose : y ∈ finiteScoreBall h₄ z := (mem_finiteScoreBall h₄ z y).mpr
            (centreScore_centres_close hr P hP.1 hP.2 (by linarith) (by linarith))
          exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hfit' z hclose)).1]) (hD z)

end Bost.LocallyCompact

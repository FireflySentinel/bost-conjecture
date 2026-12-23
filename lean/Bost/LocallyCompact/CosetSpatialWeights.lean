module

public import Bost.LocallyCompact.CosetSpatialPair

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {I S : Type*} [Fintype I] [Fintype S]

def upperCentreWeight (Λ : ℝ) (E : I → ℝ) (i : I) : ℝ :=
  gibbsProbability Λ 0.80 (scoreCutoff 0.70 0.75 ∘ E) E (.inr i)

def lowerCentreWeight (Λ : ℝ) (E : I → ℝ) (i : I) : ℝ :=
  gibbsProbability Λ 0.65 (scoreCutoff 0.55 0.60 ∘ E) E (.inr i)

def reconstructedScore (Λ : ℝ) (E : I → ℝ) (inside : I → I → Prop)
    [DecidableRel inside] (fit : I → I → ℝ) (i : I) : ℝ :=
  ∑ z, if inside i z then lowerCentreWeight Λ E z * fit i z else 0

theorem spatialWeights_variance_ge {Λ : ℝ} (hΛ : 0 < Λ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 0.70)
    (hentropy : Real.log (Fintype.card (Unit ⊕ I))/Λ ≤ ε)
    (hstar : Real.exp (-(0.05*Λ)) ≤ ε)
    (ν : S → ℝ) (hn : ∀ s, 0 ≤ ν s) (hν : ∑ s, ν s = 1)
    (E : S → I → ℝ) (hE : ∀ s i, E s i ∈ Set.Icc 0 1)
    (q : S → ℝ) (hmax : ∀ s, ∃ i, E s i = q s)
    (qbar : ℝ) (hqbar : ∀ i, finiteMean ν (fun s => E s i) ≤ qbar)
    (inside : I → I → Prop) [DecidableRel inside]
    (hclose : ∀ s i z, 0.70 < E s i → 0.55 < E s z → inside i z)
    (fit : S → I → I → ℝ) (hfit : ∀ s i z, inside i z → |fit s i z - E s i| ≤ ε) :
    let U := fun s => upperCentreWeight Λ (E s)
    let C := fun s => reconstructedScore Λ (E s) inside (fit s)
    finiteMean ν (fun s => max 0 (q s-0.80))-max 0 (qbar-0.80)-4*ε ≤
      finiteMean ν (fun s => ∑ i, U s i*C s i) -
        ∑ i, finiteMean ν (fun s => U s i)*finiteMean ν (fun s => C s i) := by
  dsimp only
  refine spatialPair_variance_ge ν hn hν _ E _ _ qbar hε (fun s i => ?_)
    (fun s => gibbs_centre_mass_le_one _ _ _ _) ?_ ?_ ?_ hqbar
  · exact (gibbsProbability_mem _ _ _ _).1 (.inr i)
  · intro s i
    let D := lowerCentreWeight Λ (E s)
    have hD (z : I) : 0 ≤ D z := (gibbsProbability_mem _ _ _ _).1 (.inr z)
    have hm : ∑ z, D z ≤ 1 := gibbs_centre_mass_le_one _ _ _ _
    unfold reconstructedScore
    calc
      _ ≤ ∑ z, D z*(E s i+ε) := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hz : inside i z
        · rw [ite_eq_left hz]
          have h := (abs_le.mp (hfit s i z hz)).2
          exact mul_le_mul_of_nonneg_left (by linarith) (hD z)
        · rw [ite_eq_right hz]
          exact mul_nonneg (hD z) (add_nonneg (hE s i).1 hε)
      _ ≤ E s i+ε := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (add_nonneg (hE s i).1 hε)
  · intro s i hi
    have hi' : 0.70 < E s i := scoreCutoff_gibbs_pos (by norm_num : (0.70:ℝ) < 0.75) (E s) i hi
    let D := lowerCentreWeight Λ (E s)
    have hD (z : I) : 0 ≤ D z := (gibbsProbability_mem _ _ _ _).1 (.inr z)
    have hm : 1-ε ≤ ∑ z, D z := (sub_le_sub_left hstar 1).trans (lower_gibbs_mass hΛ _ hi')
    have hnonneg : 0 ≤ E s i-ε := by linarith
    have hterm (z : I) : D z*(E s i-ε) ≤ if inside i z then D z*fit s i z else 0 := by
      rcases (hD z).eq_or_lt with hzero | hpos
      · simp [← hzero]
      · have hz' : 0.55 < E s z :=
          scoreCutoff_gibbs_pos (by norm_num : (0.55:ℝ) < 0.60) (E s) z hpos
        have hz := hclose s i z hi' hz'
        rw [ite_eq_left hz]
        have h := (abs_le.mp (hfit s i z hz)).1
        exact mul_le_mul_of_nonneg_left (by linarith) (hD z)
    unfold reconstructedScore
    have hmul := mul_le_mul_of_nonneg_right hm hnonneg
    calc
      _ ≤ (1-ε)*(E s i-ε) := by nlinarith [mul_nonneg hε (sub_nonneg.mpr (hE s i).2),sq_nonneg ε]
      _ ≤ ∑ z, D z*(E s i-ε) := by rwa [← Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hterm z
  · intro s
    exact (sub_le_sub_left hentropy (max 0 (q s-0.80))).trans (upper_gibbs_moment hΛ _ (hmax s))

end Bost.LocallyCompact

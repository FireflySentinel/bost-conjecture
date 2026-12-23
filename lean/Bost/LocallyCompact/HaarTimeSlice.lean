module

public import Bost.LocallyCompact.HaarTimeSplice

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Bost.LocallyCompact

theorem mem_orderedTimeSimplex_head (m : ℕ) (T : ℝ) (z : (Fin 1 → ℝ) × (Fin m → ℝ)) :
    timeSplice 1 m z ∈ orderedTimeSimplex (1+m) T ↔
      z.1 0 ∈ Icc 0 T ∧ z.2 ∈ orderedTimeSimplex m (T-z.1 0) := by
  have hlast : lastAbsolute 1 z.1 = z.1 0 := by simp [lastAbsolute]
  constructor
  · intro h
    refine ⟨by simpa only [timeSplice_left] using h.2 ((0:Fin 1).castAdd m),⟨?_,?_⟩⟩
    · intro i j hij
      have he := h.1 (show i.natAdd 1 ≤ j.natAdd 1 by
        change 1+i.val ≤ 1+j.val
        exact Nat.add_le_add_left hij 1)
      rw [timeSplice_right,timeSplice_right] at he
      exact le_of_add_le_add_left he
    · intro i
      have h₀ := h.1 (show (0:Fin 1).castAdd m ≤ i.natAdd 1 by change 0 ≤ 1+i.val; omega)
      have h₁ := (h.2 (i.natAdd 1)).2
      rw [timeSplice_left,timeSplice_right,hlast] at h₀
      rw [timeSplice_right,hlast] at h₁
      exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      induction i using Fin.addCases with
      | left i =>
        rw [Subsingleton.elim i (0:Fin 1)]
        induction j using Fin.addCases with
        | left j => rw [Subsingleton.elim j (0:Fin 1)]
        | right j =>
          rw [timeSplice_left,timeSplice_right,hlast]
          exact le_add_of_nonneg_right (h₂.2 j).1
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          have he : 1+i.val ≤ j.val := hij
          omega
        | right j =>
          rw [timeSplice_right,timeSplice_right]
          have he : 1+i.val ≤ 1+j.val := hij
          exact add_le_add le_rfl (h₂.1 (show i ≤ j from Nat.le_of_add_le_add_left he))
    · intro i
      induction i using Fin.addCases with
      | left i =>
        simpa only [timeSplice_left,Subsingleton.elim i (0:Fin 1)] using h₁
      | right i =>
        rw [timeSplice_right,hlast]
        exact ⟨add_nonneg h₁.1 (h₂.2 i).1,by linarith [(h₂.2 i).2]⟩

theorem integral_orderedTimeSimplex_head {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (m : ℕ) (T : ℝ) (f : (Fin (1+m) → ℝ) → V)
    (hf : IntegrableOn f (orderedTimeSimplex (1+m) T)) :
    (∫ w in orderedTimeSimplex (1+m) T, f w) =
      ∫ t : Fin 1 → ℝ in (fun t => t 0) ⁻¹' Icc 0 T,
        ∫ u in orderedTimeSimplex m (T-t 0), f (timeSplice 1 m (t,u)) := by
  let E := orderedTimeSimplex (1+m) T
  let P := (Fin 1 → ℝ) × (Fin m → ℝ)
  let e := timeSplice 1 m
  let F := (E.indicator f) ∘ e
  have hE : MeasurableSet E := (isCompact_orderedTimeSimplex (1+m) T).measurableSet
  have hF : Integrable F (volume : Measure P) :=
    (volumePreserving_timeSplice 1 m).integrable_comp_of_integrable ((integrable_indicator_iff hE).mpr hf)
  let I := (fun t : Fin 1 → ℝ => t 0) ⁻¹' Icc 0 T
  have hI : MeasurableSet I := (measurable_pi_apply 0) measurableSet_Icc
  calc
    _ = ∫ z : P, F z := by
      rw [← integral_indicator hE]
      exact ((volumePreserving_timeSplice 1 m).integral_comp e.measurableEmbedding _).symm
    _ = ∫ t : Fin 1 → ℝ, ∫ u : Fin m → ℝ, F (t,u) := by
      rw [Measure.volume_eq_prod] at hF ⊢
      exact integral_prod F hF
    _ = _ := by
      rw [← integral_indicator hI]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      by_cases ht : t ∈ I
      · rw [indicator_of_mem ht,← integral_indicator (isCompact_orderedTimeSimplex m (T-t 0)).measurableSet]
        apply integral_congr_ae
        refine ae_of_all _ fun u => ?_
        change E.indicator f (e (t,u)) = (orderedTimeSimplex m (T-t 0)).indicator (fun u => f (e (t,u))) u
        have he : e (t,u) ∈ E ↔ u ∈ orderedTimeSimplex m (T-t 0) :=
          (mem_orderedTimeSimplex_head m T (t,u)).trans (and_iff_right (show t 0 ∈ Icc 0 T from ht))
        by_cases hw : e (t,u) ∈ E
        · rw [indicator_of_mem hw,indicator_of_mem (he.mp hw)]
        · rw [indicator_of_notMem hw,indicator_of_notMem (fun hm => hw (he.mpr hm))]
      · rw [indicator_of_notMem ht]
        have hz (u : Fin m → ℝ) : F (t,u) = 0 := indicator_of_notMem
          (fun he => ht ((mem_orderedTimeSimplex_head m T (t,u)).mp he).1) _
        simp only [hz,integral_zero]

end Bost.LocallyCompact

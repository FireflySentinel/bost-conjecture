module

public import Bost.LocallyCompact.CosetSmoothing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {S V : Type*} [MeasurableSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem independentPair_variance (ν : Measure S) [IsProbabilityMeasure ν]
    (K : V →L[ℝ] V →L[ℝ] ℝ) (Y : S → V) (hY : Integrable Y ν)
    (hdiag : Integrable (fun u => K (Y u) (Y u)) ν) :
    (∫ u, ∫ v, K (Y u-Y v) (Y u) ∂ν ∂ν) =
      (∫ u, K (Y u) (Y u) ∂ν) - K (∫ u, Y u ∂ν) (∫ u, Y u ∂ν) := by
  have hinner (u : S) : (∫ v, K (Y u-Y v) (Y u) ∂ν) =
      K (Y u) (Y u)-K (∫ v, Y v ∂ν) (Y u) := by
    let L := K.flip (Y u)
    have he (v : S) : K (Y u-Y v) (Y u) = K (Y u) (Y u)-L (Y v) := by
      simp [L,map_sub]
    simp_rw [he]
    rw [integral_sub (integrable_const _) (L.integrable_comp hY),integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,L.integral_comp_comm hY]
    rfl
  simp_rw [hinner]
  let L := K (∫ v, Y v ∂ν)
  change (∫ u, K (Y u) (Y u)-L (Y u) ∂ν) = _
  rw [integral_sub hdiag (L.integrable_comp hY),L.integral_comp_comm hY]

theorem independentPair_variance_of_velocity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (K : V →L[ℝ] V →L[ℝ] ℝ) (Y dY : ℝ → V)
    (hY : Integrable Y ν) (hdiag : Integrable (fun u => K (Y u) (Y u)) ν)
    (hder : ∀ t, HasDerivAt Y (dY t) t) (hi : ∀ u v, IntervalIntegrable dY volume v u) :
    (∫ u, ∫ v, K (∫ t in v..u, dY t) (Y u) ∂ν ∂ν) =
      (∫ u, K (Y u) (Y u) ∂ν) - K (∫ u, Y u ∂ν) (∫ u, Y u ∂ν) := by
  have hFTC (u v : ℝ) : (∫ t in v..u, dY t) = Y u-Y v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hi u v)
  simp_rw [hFTC]
  exact independentPair_variance ν K Y hY hdiag

theorem sum_layer_energy_ge (m : ℕ) (energy potential loss : ℕ → ℝ)
    (h : ∀ j < m, potential j-potential (j+1)-loss j ≤ energy j) :
    potential 0-potential m-(∑ j ∈ Finset.range m, loss j) ≤
      ∑ j ∈ Finset.range m, energy j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hh := ih fun j hj => h j (hj.trans m.lt_succ_self)
    linarith [h m m.lt_succ_self]

end Bost.LocallyCompact

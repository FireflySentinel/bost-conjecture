module

public import Bost.LocallyCompact.CosetSpatialWeights
public import Bost.LocallyCompact.CosetLayerEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Bost.LocallyCompact

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (ν : Measure S) [IsProbabilityMeasure ν]

theorem spatialPair_integral_variance_ge
    (U E C : S → I → ℝ) (φ : S → ℝ) (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hUi : ∀ i, Integrable (fun s => U s i) ν)
    (hEi : ∀ i, Integrable (fun s => E s i) ν)
    (hCi : ∀ i, Integrable (fun s => C s i) ν)
    (hUC : ∀ i, Integrable (fun s => U s i*C s i) ν) (hφ : Integrable φ ν)
    (hU : ∀ s i, 0 ≤ U s i) (hUm : ∀ s, ∑ i, U s i ≤ 1)
    (hupper : ∀ s i, C s i ≤ E s i+ε)
    (hlower : ∀ s i, 0 < U s i → E s i-2*ε ≤ C s i)
    (hmoment : ∀ s, φ s-ε ≤ ∑ i, U s i*(E s i-0.80))
    (hq : ∀ i, (∫ s, E s i ∂ν) ≤ q) :
    (∫ s, φ s ∂ν)-max 0 (q-0.80)-4*ε ≤
      (∫ s, ∑ i, U s i*C s i ∂ν) -
        ∑ i, (∫ s, U s i ∂ν)*(∫ s, C s i ∂ν) := by
  let mass := fun s => ∑ i, U s i
  let lhs := fun s => ∑ i, U s i*C s i
  let Ebar := fun i => ∫ s, E s i ∂ν
  let Ubar := fun i => ∫ s, U s i ∂ν
  let Cbar := fun i => ∫ s, C s i ∂ν
  have hu (i : I) : 0 ≤ Ubar i := integral_nonneg fun s => hU s i
  have hmass : (∑ i, Ubar i) = ∫ s, mass s ∂ν :=
    (integral_finsetSum _ (fun i _ => hUi i)).symm
  have him : Integrable mass ν := integrable_finsetSum _ fun i _ => hUi i
  have hconst (r : ℝ) : (∫ _ : S, r ∂ν) = r := by
    rw [integral_const, MeasureTheory.Measure.real, measure_univ, ENNReal.toReal_one,one_smul]
  have hm : (∑ i, Ubar i) ≤ 1 := by
    rw [hmass, ← hconst 1]
    exact integral_mono him (integrable_const _) hUm
  have hlow (s : S) : φ s+0.80*mass s-3*ε ≤ lhs s := by
    have hlo (i : I) : U s i*(E s i-2*ε) ≤ U s i*C s i := by
      rcases (hU s i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hlower s i h) h.le
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlo i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    have hh' := hmoment s
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh'
    have hm' : mass s ≤ 1 := hUm s
    have he : (mass s)*(2*ε) ≤ 2*ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') hε]
    change _ ≤ ∑ i, U s i*C s i
    change φ s-ε ≤ (∑ i, U s i*E s i)-(mass s)*0.80 at hh'
    change (∑ i, U s i*E s i)-mass s*(2*ε) ≤ _ at hh
    linarith
  have hsum : Integrable lhs ν := integrable_finsetSum _ fun i _ => hUC i
  have hL := integral_mono ((hφ.add (him.const_mul (0.80:ℝ))).sub (integrable_const (3*ε))) hsum hlow
  have hM := integral_add hφ (him.const_mul (0.80:ℝ))
  have hS := integral_sub (hφ.add (him.const_mul (0.80:ℝ))) (integrable_const (3*ε))
  simp only [Pi.add_apply,Pi.sub_apply] at hM hS hL
  rw [hS,hM,integral_const_mul,hconst] at hL
  have hC (i : I) : Cbar i ≤ Ebar i+ε := by
    have h := integral_mono (hCi i) ((hEi i).add (integrable_const ε)) (fun s => hupper s i)
    have he := integral_add (hEi i) (integrable_const ε)
    simp only [Pi.add_apply] at he h
    rw [he,hconst] at h
    exact h
  have hright : (∑ i, Ubar i*Cbar i) ≤ max 0 (q-0.80)+0.80*(∑ i, Ubar i)+ε := by
    have hq' (i : I) : Cbar i ≤ q+ε := by linarith only [hC i,hq i]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hq' i) (hu i))
    rw [← Finset.sum_mul] at hh
    refine hh.trans ?_
    have hq' : q ≤ 0.80 + max 0 (q-0.80) := by linarith [le_max_right 0 (q-0.80)]
    have hnonneg : 0 ≤ max 0 (q-0.80) := le_max_left _ _
    have hM : 0 ≤ ∑ i, Ubar i := Finset.sum_nonneg fun i _ => hu i
    have ha := mul_le_mul_of_nonneg_left hq' hM
    have hb := mul_le_mul_of_nonneg_right hm hnonneg
    have hc := mul_le_mul_of_nonneg_right hm hε
    nlinarith only [ha,hb,hc]
  change _ ≤ (∫ s, lhs s ∂ν) - ∑ i, Ubar i*Cbar i
  rw [hmass] at hright
  linarith only [hL,hright]

end Bost.LocallyCompact

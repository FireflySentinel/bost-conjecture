module

public import Bost.LocallyCompact.CosetKineticEnergy
public import Bost.LocallyCompact.CosetInitialEnergy

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Bost.LocallyCompact

theorem terminal_displacement_sq_le {J : Type*} [Fintype J] (M dM : ℝ → J → ℝ)
    (E : ℝ → ℝ) {a b F : ℝ} (hab : a ≤ b) (_ : 0 ≤ F)
    (hder : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => M s i) (dM t i) t)
    (hL : ∀ i, MemLp (fun s => dM s i) 2 (volume.restrict (Icc a b)))
    (hE : IntegrableOn E (Icc a b))
    (hpoint : ∀ t ∈ Icc a b, (∑ i, (dM t i)^2) ≤ F*E t) :
    (∑ i, (M b i-M a i)^2) ≤ F*(b-a)*(∫ t in a..b, E t) := by
  let μ := volume.restrict (Icc a b)
  have hv : μ.real univ = b-a := by
    simp [μ, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hIi (i : J) : Integrable (fun s => dM s i) μ := (hL i).integrable (by norm_num)
  have hSq (i : J) : Integrable (fun s => (dM s i)^2) μ := (hL i).integrable_sq
  have hicc (f : ℝ → ℝ) : (∫ t, f t ∂μ) = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hftc (i : J) : (∫ t, dM t i ∂μ) = M b i-M a i := by
    rw [hicc]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hder t (by simpa only [uIcc_of_le hab] using ht) i)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hIi i
  have hterm (i : J) : (M b i-M a i)^2 ≤ (b-a)*(∫ t, (dM t i)^2 ∂μ) := by
    have hone : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const _
    have hh := sq_integral_mul_le hone (hL i)
    simpa only [one_mul,one_pow,hftc,integral_const,smul_eq_mul,hv,mul_one] using hh
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hSq i)] at hs
  have hm : (∫ t, ∑ i, (dM t i)^2 ∂μ) ≤ ∫ t, F*E t ∂μ := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hSq i) (hE.const_mul F) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht using hpoint t ht
  rw [integral_const_mul] at hm
  calc
    _ ≤ (b-a)*(∫ t, ∑ i, (dM t i)^2 ∂μ) := hs
    _ ≤ (b-a)*(F*(∫ t, E t ∂μ)) := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hab)
    _ = _ := by rw [hicc]; ring

theorem integral_low_endpoint_le (P : ℝ → ℝ) (q : ℝ → ℝ) {a b ρ : ℝ}
    (ha : 0 ≤ ρ) (hb : a+ρ ≤ b)
    (hP : IntegrableOn P (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ P t)
    (hl : q a ≤ 0.72 → ∀ t ∈ Icc a (a+ρ), 1/5 ≤ P t)
    (hr : q b ≤ 0.72 → ∀ t ∈ Icc (b-ρ) b, 1/5 ≤ P t) :
    (if min (q a) (q b) ≤ 0.72 then ρ/5 else 0) ≤ ∫ t in a..b, P t := by
  have hab : a ≤ b := by linarith
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hwindow {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
      (hsize : d-c = ρ) (h : ∀ t ∈ Icc c d, 1/5 ≤ P t) :
      ρ/5 ≤ ∫ t in Icc a b, P t := by
    calc
      ρ/5 = ∫ _ : ℝ in Icc c d, 1/5 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd),
          smul_eq_mul, hsize]
        ring
      _ ≤ ∫ t in Icc c d, P t := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hP.mono_set hsub) measurableSet_Icc h
      _ ≤ _ := setIntegral_mono_set hP (ae_restrict_of_forall_mem measurableSet_Icc hn)
        (ae_of_all _ hsub)
  split_ifs with hd
  · rcases min_le_iff.mp hd with hd | hd
    · exact hwindow (by linarith) (Icc_subset_Icc_right hb) (by ring) (hl hd)
    · exact hwindow (by linarith) (Icc_subset_Icc_left (by linarith)) (by ring) (hr hd)
  · exact setIntegral_nonneg measurableSet_Icc hn

theorem transport_log_le (m : ℕ) (A P ε : ℕ → ℝ → ℝ) (B D : ℝ → ℝ)
    {a b n N τ εtotal cost endpoint drift : ℝ} (hab : a ≤ b)
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hτ : 0 ≤ τ)
    (hA : ∀ j < m, IntervalIntegrable (A j) volume a b)
    (hB : IntervalIntegrable B volume a b)
    (hD : IntervalIntegrable D volume a b)
    (henergy : ∀ s ∈ Icc a b, ∀ j < m, P j s-P (j+1) s-ε j s ≤ A j s)
    (hstart : ∀ s ∈ Icc a b, P 0 s = 1/5-D s)
    (hloss : ∀ s ∈ Icc a b, ∑ j ∈ Finset.range m, ε j s ≤ εtotal)
    (hcost : (∫ s in a..b, D s) ≤ cost)
    (hendpoint : endpoint ≤ ∫ s in a..b, 1/5-P m s)
    (hpotential : IntervalIntegrable (fun s => 1/5-P m s) volume a b)
    (hdrift : drift ≤ ∫ s in a..b, B s) :
    (∫ s in a..b, -τ*(n*(∑ j ∈ Finset.range m, A j s)+N*B s)) ≤
      τ*(n*((b-a)*εtotal+cost-endpoint)-N*drift) := by
  let S := fun s => ∑ j ∈ Finset.range m, A j s
  have hS : IntervalIntegrable S volume a b := by
    simpa only [S, ← Finset.sum_apply] using
      IntervalIntegrable.sum (Finset.range m) (fun j hj => hA j (Finset.mem_range.mp hj))
  have hp (s : ℝ) (hs : s ∈ Icc a b) : 1/5-P m s-D s-εtotal ≤ S s := by
    have hh := sum_layer_energy_ge m (fun j => A j s) (fun j => P j s) (fun j => ε j s)
      (henergy s hs)
    rw [hstart s hs] at hh
    exact (by linarith [hloss s hs] : 1/5-P m s-D s-εtotal ≤
      (1/5-D s)-P m s-(∑ j ∈ Finset.range m, ε j s)).trans hh
  have hmono := intervalIntegral.integral_mono_on hab ((hpotential.sub hD).sub intervalIntegrable_const)
    hS hp
  rw [intervalIntegral.integral_sub (hpotential.sub hD) intervalIntegrable_const,
    intervalIntegral.integral_sub hpotential hD,intervalIntegral.integral_const,smul_eq_mul] at hmono
  have hSm : endpoint-cost-(b-a)*εtotal ≤ ∫ s in a..b, S s := by linarith
  change (∫ s in a..b, -τ*(n*S s+N*B s)) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hS.const_mul n) (hB.const_mul N),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hSm hn) (mul_le_mul_of_nonneg_left hdrift hN)
  have hh' := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hτ)
  convert hh' using 1 ; ring

end Bost.LocallyCompact

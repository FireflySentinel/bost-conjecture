module

public import Bost.LocallyCompact.CosetPositiveFit
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section
open Filter Topology Set

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def softMaximumGradient (Λ : ℝ) (w v : I → ℝ) : ℝ :=
  (∑ i, (Real.exp (Λ*w i)-Real.exp (-Λ*w i))*v i) /
    (∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i)))

theorem hasDerivAt_softMaximum_line {Λ : ℝ} (hΛ : 0 < Λ) (w v : I → ℝ) :
    HasDerivAt (fun t : ℝ => softMaximum Λ (w+t • v)) (softMaximumGradient Λ w v) 0 := by
  have h (i : I) : HasDerivAt (fun t : ℝ => w i+t*v i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (w i))
  have H (i : I) : HasDerivAt
      (fun t : ℝ => Real.exp (Λ*(w i+t*v i)) + Real.exp (-Λ*(w i+t*v i)))
      (Λ*((Real.exp (Λ*w i)-Real.exp (-Λ*w i))*v i)) 0 := by
    convert ((h i).const_mul Λ).exp.add (((h i).const_mul (-Λ)).exp) using 1
    simp
    ring
  have HH := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => H i)
  have hlog := (HH.log (by simpa using (softMaximum_sum_pos Λ w).ne')).div_const Λ
  change HasDerivAt (fun t : ℝ => Real.log (∑ i, (Real.exp (Λ*(w i+t*v i))+
    Real.exp (-Λ*(w i+t*v i))))/Λ) (softMaximumGradient Λ w v) 0
  convert hlog using 1
  simp only [softMaximumGradient, zero_mul, add_zero, ← Finset.mul_sum]
  field_simp [hΛ.ne', (softMaximum_sum_pos Λ w).ne']

omit [Nonempty J] in
theorem hasDerivAt_negativeEntropy_line (q v : J → ℝ) (hq : ∀ i, 0 < q i) :
    HasDerivAt (fun t : ℝ => negativeEntropy (q+t • v))
      (∑ i, (Real.log (q i)+1)*v i) 0 := by
  have H (i : J) : HasDerivAt (fun t : ℝ => q i+t*v i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (q i))
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
    have h := Real.hasDerivAt_mul_log (show q i+(0:ℝ)*v i ≠ 0 by simpa using (hq i).ne')
    simpa only [Function.comp_def, zero_mul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      h.comp (0:ℝ) (H i)

theorem entropy_fit_stationarity {Λ : ℝ} (hΛ : 0 < Λ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ)
    (q : J → ℝ) (hq : q ∈ probabilityWeights J)
    (hmin : IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q)
    (v : J → ℝ) (hv : ∑ i, v i = 0) :
    softMaximumGradient Λ (T q-p) (T v) + (∑ i, Real.log (q i)*v i)/Λ = 0 := by
  have hpos := entropy_fit_pos hΛ T p q hq hmin
  have hlocal : IsLocalMin (fun t : ℝ => entropicObjective Λ T p (q+t • v)) 0 := by
    have hcoord (i : J) : ∀ᶠ t : ℝ in 𝓝 0, 0 < q i+t*v i := by
      have hc : Continuous (fun t : ℝ => q i+t*v i) := by fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hpos i)
    have hh := (Filter.eventually_all_finite (l := 𝓝 (0:ℝ)) (p := fun i t => 0 < q i+t*v i)
      (Set.finite_univ (α := J))).mpr
      (fun i _ => hcoord i)
    filter_upwards [hh] with t ht
    have hm : q+t • v ∈ probabilityWeights J := by
      refine ⟨fun i => (ht i ⟨⟩).le, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hq.2, mul_zero, add_zero]
    simpa using hmin hm
  have hsoft := hasDerivAt_softMaximum_line hΛ (T q-p) (T v)
  have hent := (hasDerivAt_negativeEntropy_line q v hpos).div_const Λ
  have he : (fun t : ℝ => entropicObjective Λ T p (q+t • v)) =
      (fun t : ℝ => softMaximum Λ (T q-p+t • T v) + negativeEntropy (q+t • v)/Λ) := by
    funext t
    simp only [entropicObjective, map_add, map_smul, add_sub_right_comm]
  rw [he] at hlocal
  have HD := (hsoft.add hent).deriv
  have H0 := hlocal.deriv_eq_zero
  change deriv (fun t : ℝ => softMaximum Λ (T q-p+t • T v) + negativeEntropy (q+t • v)/Λ) 0 = _ at HD
  rw [H0] at HD
  simpa only [add_mul, one_mul, Finset.sum_add_distrib, hv, add_zero] using HD.symm

end Bost.LocallyCompact

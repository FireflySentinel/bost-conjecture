module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Filter CStarAlgebra
open scoped Topology

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

private theorem nonneg_of_conjugate_le (d x : D) (hd : IsSelfAdjoint d)
    (hd₁ : ‖d‖ < 1) (hx : d*x*d ≤ x) : 0 ≤ x := by
  have hk (n : ℕ) : d^n*x*d^n ≤ x := by
    induction n with
    | zero => simp
    | succ n hn =>
      have h := star_left_conjugate_le_conjugate hn d
      rw [hd.star_eq] at h
      calc
        d^(n+1)*x*d^(n+1) = (d*d^n)*x*(d^n*d) := congrArg₂ (fun u v => u*x*v) (pow_succ' d n) (pow_succ d n)
        _ = d*(d^n*x*d^n)*d := by simp only [mul_assoc]
        _ ≤ x := h.trans hx
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd₁
  have hlim : Tendsto (fun n : ℕ => d^n*x*d^n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (h.mul tendsto_const_nhds).mul h
  exact le_of_tendsto' hlim hk

private theorem lyapunov_nonneg_aux (a x : D) (e s : ℝ) (he : 0 < e) (hs : 0 < s)
    (ha : e • (1 : D) ≤ a) (haS : IsSelfAdjoint a) (hx : IsSelfAdjoint x)
    (hax : s • (1 : D) ≤ a*x+x*a) : 0 ≤ x := by
  let t := min ((1+‖a‖)⁻¹) (min ((1+e)⁻¹) (s/(1+‖a*x*a‖)))
  have ht : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have htA : t*‖a‖ ≤ 1 := by
    have h := min_le_left ((1+‖a‖)⁻¹) (min ((1+e)⁻¹) (s/(1+‖a*x*a‖)))
    have hh : t*(1+‖a‖) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using h)
    nlinarith [norm_nonneg a]
  have hte : t*e ≤ 1 := by
    have h := (min_le_right ((1+‖a‖)⁻¹) (min ((1+e)⁻¹) (s/(1+‖a*x*a‖)))).trans (min_le_left _ _)
    have hh : t*(1+e) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using h)
    linarith
  have htX : t*‖a*x*a‖ ≤ s := by
    have h := (min_le_right ((1+‖a‖)⁻¹) (min ((1+e)⁻¹) (s/(1+‖a*x*a‖)))).trans (min_le_right _ _)
    have hh : t*(1+‖a*x*a‖) ≤ s := (le_div_iff₀ (by positivity)).mp h
    linarith
  let d := 1-t • a
  have ha' : a ≤ ‖a‖ • (1 : D) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using haS.le_algebraMap_norm_self
  have h₁ : t • a ≤ (1 : D) := by
    calc
      t • a ≤ t • (‖a‖ • (1 : D)) := smul_le_smul_of_nonneg_left ha' ht.le
      _ = (t*‖a‖) • (1 : D) := smul_smul _ _ _
      _ ≤ (1 : ℝ) • (1 : D) := smul_le_smul_of_nonneg_right htA zero_le_one
      _ = 1 := one_smul _ _
  have hd : 0 ≤ d := sub_nonneg.mpr h₁
  have hdS : IsSelfAdjoint d := hd.isSelfAdjoint
  have hdle : d ≤ (1-t*e) • (1 : D) := by
    have h := smul_le_smul_of_nonneg_left ha ht.le
    have heq : (1-t*e) • (1 : D) = 1-t • (e • (1 : D)) := by rw [sub_smul,one_smul,smul_smul]
    rw [heq]
    exact sub_le_sub_left h 1
  have hd₁ : ‖d‖ < 1 := ((norm_le_iff_le_algebraMap d (sub_nonneg.mpr hte) hd).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hdle)).trans_lt (sub_lt_self _ (mul_pos ht he))
  have hS : IsSelfAdjoint (a*x*a) := by
    change star (a*x*a)=a*x*a
    rw [star_mul,star_mul,haS.star_eq,hx.star_eq,mul_assoc]
  have hAXA : t • (a*x*a) ≤ s • (1 : D) := by
    have hX : a*x*a ≤ ‖a*x*a‖ • (1 : D) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hS.le_algebraMap_norm_self
    exact (smul_le_smul_of_nonneg_left hX ht.le).trans
      (by rw [smul_smul]; exact smul_le_smul_of_nonneg_right htX zero_le_one)
  have hdis : x-d*x*d=t • (a*x+x*a-t • (a*x*a)) := by
    dsimp only [d]
    simp only [mul_sub,sub_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add]
    abel
  apply nonneg_of_conjugate_le d x hdS hd₁
  apply sub_nonneg.mp
  rw [hdis]
  exact smul_nonneg ht.le (sub_nonneg.mpr (hAXA.trans hax))

theorem lyapunov_nonneg (a x : D) (e : ℝ) (he : 0<e) (ha : e • (1 : D) ≤ a)
    (hx : IsSelfAdjoint x) (h : 0≤a*x+x*a) : 0≤x := by
  have haS : IsSelfAdjoint a := ((smul_nonneg he.le (zero_le_one : (0 : D) ≤ 1)).trans ha).isSelfAdjoint
  have hh (r : ℝ) (hr : 0<r) : 0 ≤ x+r • (1 : D) := by
    have hS : IsSelfAdjoint (x+r • (1 : D)) := hx.add ((smul_nonneg hr.le (zero_le_one : (0 : D) ≤ 1)).isSelfAdjoint)
    apply lyapunov_nonneg_aux a _ e (2*r*e) he (by positivity) ha haS hS
    have hb : a*(x+r • (1 : D))+(x+r • (1 : D))*a =
        a*x+x*a+(2*r) • a := by
      rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_smul,two_smul]
      abel
    rw [hb]
    have he' := smul_le_smul_of_nonneg_left ha (show 0≤2*r by positivity)
    rw [smul_smul] at he'
    exact he'.trans (le_add_of_nonneg_left h)
  let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => x+u n • (1 : D)) atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero] using (tendsto_const_nhds (x := x)).add (hu.smul (tendsto_const_nhds (x := (1 : D))))
  exact ge_of_tendsto' hlim fun n => hh (u n) (by dsimp only [u]; positivity)

theorem localized_sign_anticommutator_nonneg (a s x p : D) (e : ℝ) (he : 0<e) (ha : e • (1 : D) ≤ a)
    (hs : IsSelfAdjoint s) (hx : IsSelfAdjoint x) (hp : p*(s*s)=p)
    (hsa : Commute s a) (hsp : Commute s p) (hap : Commute a p)
    (h : 0≤p*((a*s)*x+x*(a*s))*star p) : 0≤p*(s*x+x*s)*star p := by
  have haS : IsSelfAdjoint a := ((smul_nonneg he.le (zero_le_one : (0 : D) ≤ 1)).trans ha).isSelfAdjoint
  have hsP : Commute s (star p) := by
    have heq := congrArg star hsp.eq
    rw [star_mul,star_mul,hs.star_eq] at heq
    exact heq.symm
  have haP : Commute a (star p) := by
    have heq := congrArg star hap.eq
    rw [star_mul,star_mul,haS.star_eq] at heq
    exact heq.symm
  have hp' : (s*s)*star p=star p := by
    have hh := congrArg star hp
    simpa only [star_mul,hs.star_eq] using hh
  let V := p*(s*x+x*s)*star p
  have hS : IsSelfAdjoint V := by
    change star (p*(s*x+x*s)*star p)=p*(s*x+x*s)*star p
    simp only [star_mul,star_star,star_add,hs.star_eq,hx.star_eq]
    rw [add_comm (x*s),mul_assoc]
  apply lyapunov_nonneg a _ e he ha hS
  let Y := (a*s)*x+x*(a*s)
  have hY : 0≤p*Y*star p := h
  have hYY : 0≤s*(p*Y*star p)*s := by
    simpa only [hs.star_eq] using star_left_conjugate_nonneg hY s
  have h₁ : p*s*(a*s)=p*a := by
    calc
      _ = p*(s*a)*(s) := by noncomm_ring
      _ = p*a*(s*s) := by rw [hsa.eq]; noncomm_ring
      _ = a*(p*(s*s)) := by rw [← hap.eq,mul_assoc]
      _ = _ := by rw [hp,hap.eq]
  have h₂ : (a*s)*s*star p=a*star p := by rw [mul_assoc a s s,mul_assoc a (s*s),hp']
  have hEq : a*V+V*a=p*Y*star p+s*(p*Y*star p)*s := by
    dsimp only [V,Y]
    calc
      _ = p*((a*s)*x + x*(s*a))*star p + p*(a*x*s+s*x*a)*star p := by
        calc
          _ = (a*p)*(s*x+x*s)*star p+p*(s*x+x*s)*(star p*a) := by noncomm_ring
          _ = _ := by rw [hap.eq,← haP.eq]; noncomm_ring
      _ = p*((a*s)*x + x*(a*s))*star p + (p*s*(a*s))*(x*s*star p)+(p*s*x)*((a*s)*s*star p) := by
        rw [hsa.eq,h₁,h₂]
        noncomm_ring
      _ = p*((a*s)*x+x*(a*s))*star p+(p*s)*((a*s)*x+x*(a*s))*(s*star p) := by noncomm_ring
      _ = _ := by rw [← hsp.eq,hsP.eq]; noncomm_ring
  rw [hEq]
  exact add_nonneg hY hYY

end Bost.KK.Associativity

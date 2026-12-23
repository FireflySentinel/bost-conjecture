module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

theorem prod_jumpWeight_le {I : Type*} (S T : Finset I) (hST : S ⊆ T)
    (d : I → ℝ) (hd : ∀ i ∈ T, 0 ≤ d i) {κ : ℝ} (hκ : 0 < κ) :
    (∏ i ∈ S, (1+d i)) ≤ (1+2/κ)^S.card * Real.exp ((κ/2)*(∑ i ∈ T, d i)) := by
  have hpoint (i : I) (hi : i ∈ S) : 1+d i ≤ (1+2/κ)*Real.exp ((κ/2)*d i) := by
    have hi' := hd i (hST hi)
    have hpos : 0 ≤ (κ/2)*d i := by positivity
    have h1 := Real.one_le_exp hpos
    have hx : d i ≤ (2/κ)*Real.exp ((κ/2)*d i) := by
      have h : (κ/2)*d i ≤ Real.exp ((κ/2)*d i) := by
        linarith [Real.add_one_le_exp ((κ/2)*d i)]
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/κ by positivity)
      have he : 2/κ*((κ/2)*d i) = d i := by field_simp
      rwa [he] at hh
    exact (add_le_add h1 hx).trans_eq (by ring)
  calc
    _ ≤ ∏ i ∈ S, (1+2/κ)*Real.exp ((κ/2)*d i) :=
      Finset.prod_le_prod₀ (fun i hi => by linarith [hd i (hST hi)]) hpoint
    _ = (1+2/κ)^S.card * Real.exp ((κ/2)*(∑ i ∈ S, d i)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,← Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hST (fun i hi _ => hd i hi)) (by positivity))

theorem transported_exponential_weight_le {I : Type*} (S T : Finset I) (hST : S ⊆ T)
    (d : I → ℝ) (hd : ∀ i ∈ T, 0 ≤ d i) {κ V V' D q : ℝ} (hκ : 0 < κ)
    (hpath : ∑ i ∈ T, d i ≤ V+D) (hfinal : V' ≤ D)
    (hq : q ≤ (κ/2)*(V+D)) :
    (∏ i ∈ S, (1+d i)) * Real.exp (κ*(V'-V)) * Real.exp q ≤
      (1+2/κ)^S.card * Real.exp ((2*κ)*D) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (prod_jumpWeight_le S T hST d hd hκ) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hinit := mul_le_mul_of_nonneg_left hpath (by positivity : 0 ≤ κ/2)
  have hlast := mul_le_mul_of_nonneg_left hfinal hκ.le
  linarith

theorem transported_exponential_weight_with_gain {I : Type*} (S T : Finset I) (hST : S ⊆ T)
    (d : I → ℝ) (hd : ∀ i ∈ T, 0 ≤ d i) {κ V V' D q gain : ℝ} (hκ : 0 < κ)
    (hpath : ∑ i ∈ T, d i ≤ V+D) (hfinal : V' ≤ D)
    (hq : q ≤ (κ/2)*(V+D)+gain) :
    (∏ i ∈ S, (1+d i)) * Real.exp (κ*(V'-V)) * Real.exp q ≤
      (1+2/κ)^S.card * Real.exp ((2*κ)*D) * Real.exp gain := by
  have h := transported_exponential_weight_le S T hST d hd hκ hpath hfinal
    (show q-gain ≤ (κ/2)*(V+D) by linarith)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_nonneg gain)
  rwa [mul_assoc (a := (∏ i ∈ S, (1+d i)) * Real.exp (κ*(V'-V))),← Real.exp_add,sub_add_cancel] at hh

theorem transport_bad_gain_le {n ξ c₀ c₁ a M d q₀ q₁ : ℝ} (hn : 0 < n) (hc₁ : 0 ≤ c₁)
    (hscore : a+M ≤ c₀) (hkinetic : a+M ≤ (c₁/4)*n^(ξ/2))
    (hbad : min q₀ q₁ ≤ 0.72 ∨ (1/2)*n^(-ξ/4) ≤ d) :
    a*n-c₀*n*(if min q₀ q₁ ≤ 0.72 then 1 else 0)-c₁*n^(1+ξ)*d^2 ≤ -M*n := by
  have hkn : 0 ≤ c₁*n^(1+ξ) := mul_nonneg hc₁ (Real.rpow_nonneg hn.le _)
  by_cases hq : min q₀ q₁ ≤ 0.72
  · rw [ite_eq_left hq,mul_one]
    have hs := mul_le_mul_of_nonneg_right hscore hn.le
    have hh := mul_nonneg hkn (sq_nonneg d)
    linarith
  · have hd := hbad.resolve_left hq
    have hn' : 0 ≤ (1/2)*n^(-ξ/4) := by positivity
    have hsq := (sq_le_sq₀ hn' (hn'.trans hd)).mpr hd
    have he : c₁*n^(1+ξ)*(((1/2)*n^(-ξ/4))^2) = (c₁/4)*n^(ξ/2)*n := by
      rw [mul_pow,← Real.rpow_natCast (n^(-ξ/4)) 2,← Real.rpow_mul hn.le,
        show (-ξ/4)*((2:ℕ):ℝ) = -ξ/2 by push_cast; ring]
      have hr : n^(1+ξ)*n^(-ξ/2) = n^(ξ/2)*n := by
        calc
          _ = n^(1+ξ+(-ξ/2)) := (Real.rpow_add hn _ _).symm
          _ = n^(ξ/2+1) := congrArg (fun t : ℝ => n^t) (by ring)
          _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
      calc
        _ = (c₁/4)*(n^(1+ξ)*n^(-ξ/2)) := by ring
        _ = _ := by rw [hr]; ring
    have hbound := mul_le_mul_of_nonneg_left hsq hkn
    rw [he] at hbound
    have hcost := mul_le_mul_of_nonneg_right hkinetic hn.le
    rw [ite_eq_right hq,mul_zero,sub_zero]
    linarith

end Bost.LocallyCompact

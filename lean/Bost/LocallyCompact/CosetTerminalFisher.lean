module

public import Bost.LocallyCompact.CosetFieldFisher

@[expose] public section

noncomputable section
open Set Metric Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An

theorem terminalSquare_fisher {I : Type*} [Fintype I] (a da : I → ℝ) {D dD γ : ℝ}
    (hD : 1/2 ≤ D) (hMass : (∑ i, (a i)^2) ≤ D)
    (hγ : 0 ≤ γ) (hD' : |dD| ≤ γ*|2*∑ i, a i*da i|) :
    (∑ i, (2*a i*da i/D-(a i)^2*dD/D^2)^2/((a i)^2/D)) ≤
      (16+16*γ^2)*∑ i, (da i)^2 := by
  let A := ∑ i, (a i)^2
  let B := ∑ i, (da i)^2
  have hDp : 0 < D := by linarith
  have hBn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hAn : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCS : (∑ i, a i*da i)^2 ≤ A*B := Finset.sum_mul_sq_le_sq_mul_sq _ a da
  have hDs : dD^2 ≤ 4*γ^2*A*B := by
    have hh := (sq_le_sq₀ (abs_nonneg dD) (mul_nonneg hγ (abs_nonneg _))).mpr hD'
    rw [mul_pow,sq_abs,sq_abs,mul_pow] at hh
    calc
      _ ≤ γ^2*(2^2*(∑ i, a i*da i)^2) := hh
      _ ≤ γ^2*(2^2*(A*B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS (by norm_num : 0 ≤ (2:ℝ)^2)) (sq_nonneg _)
      _ = _ := by ring
  have hpt (i : I) : (2*a i*da i/D-(a i)^2*dD/D^2)^2/((a i)^2/D) ≤
      8*(da i)^2/D+2*(a i)^2*dD^2/D^3 := by
    by_cases hi : a i = 0
    · rw [hi]
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_div,add_zero,sub_zero]
      positivity
    · have hh : (2*da i-a i*dD/D)^2 ≤ 8*(da i)^2+2*(a i*dD/D)^2 := by
        nlinarith only [sq_nonneg (2*da i+a i*dD/D)]
      calc
        _ = (2*da i-a i*dD/D)^2/D := by field_simp
        _ ≤ (8*(da i)^2+2*(a i*dD/D)^2)/D := div_le_div_of_nonneg_right hh hDp.le
        _ = _ := by field_simp
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
  have he : (∑ i, (8*(da i)^2/D+2*(a i)^2*dD^2/D^3)) =
      8*B/D+2*A*dD^2/D^3 := by
    unfold A B
    rw [Finset.sum_add_distrib]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hfirst : 8*B/D ≤ 16*B := (div_le_iff₀ hDp).mpr (by
    nlinarith only [mul_nonneg hBn (sub_nonneg.mpr hD)])
  have hsecond : 2*A*dD^2/D^3 ≤ 16*γ^2*B := by
    have ha : 2*A*dD^2 ≤ 2*D*dD^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num)) (sq_nonneg _)
    have hb : 2*D*dD^2 ≤ 2*D*(4*γ^2*A*B) := mul_le_mul_of_nonneg_left hDs (by positivity)
    have hc : 2*D*(4*γ^2*A*B) ≤ 2*D*(4*γ^2*D*B) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by positivity : 0 ≤ 4*γ^2)) hBn)
        (by positivity)
    have hd : 2*D*(4*γ^2*D*B) ≤ (16*γ^2*B)*D^3 := by
      have ht := mul_nonneg (mul_nonneg (sq_nonneg γ) (mul_nonneg hBn (sq_nonneg D))) (sub_nonneg.mpr hD)
      nlinarith only [ht]
    exact (div_le_iff₀ (by positivity)).mpr (ha.trans (hb.trans (hc.trans hd)))
  rw [he] at hsum
  exact hsum.trans ((add_le_add hfirst hsecond).trans_eq (by ring))

variable {X : Type*} [PseudoMetricSpace X]

theorem centreSelect_fisher_of_score_bound {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    (P : X →₀ ℝ) (hP : IsProb P) (x y : X)
    {D₀ : ℝ} (hscore : ∀ z, |centreWindow r x z-centreWindow r y z| ≤ D₀) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C) (T : Finset X) :
    (∑ i : T, (Dd (jump x y) (fun Q => centreSelect r Q i.1) P)^2/centreSelect r P i.1) ≤
      (16+16*(1+2*C)^2)*(N:ℝ)*(B*(D₀))^2 := by
  let J := jump x y
  let M := fun t : ℝ => P+t • J
  obtain ⟨S,hS⟩ := centreScore_finite_support hr (P.support ∪ J.support) h₂
  let U := T ∪ S
  let score := fun (t : ℝ) (i : U) => centreScore r (M t) i.1
  let a := fun t i => scoreCutoff 0.58 0.69 (score t i)
  let da := fun i : U => deriv (scoreCutoff 0.58 0.69) (centreScore r P i.1)*
    (centreWindow r x i.1-centreWindow r y i.1)
  let σ := fun t => ∑ i, (a t i)^2
  let dσ := 2*∑ i, a 0 i*da i
  let D := fun t => σ t+Real.smoothTransition (2-2*σ t)
  let dD := (1-2*deriv Real.smoothTransition (2-2*σ 0))*dσ
  have ha (i : U) : HasDerivAt (fun t => a t i) (da i) 0 := by
    have he := hasDerivAt_centreScore_jump r P x y i.1 0
    have h := (((scoreCutoff_contDiff 0.58 0.69).differentiable (by simp))
      (centreScore r (P+0 • J) i.1)).hasDerivAt.comp 0 he
    simpa only [Function.comp_def,a,score,M,J,zero_smul,add_zero,da] using h
  have hσ : HasDerivAt σ dσ 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ha i).pow 2
    convert h using 1
    dsimp only [dσ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_one]
    ring
  have hD : HasDerivAt D dD 0 := by
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hd := ((hs.differentiable (by simp)) (2-2*σ 0)).hasDerivAt
    have h := hσ.add (hd.comp 0 ((hσ.const_mul (2:ℝ)).const_sub 2))
    have he : dD = dσ + deriv Real.smoothTransition (2-2*σ 0)*(-(2*dσ)) := by
      dsimp only [dD]
      ring
    change HasDerivAt D (dσ + deriv Real.smoothTransition (2-2*σ 0)*(-(2*dσ))) 0 at h
    rw [← he] at h
    exact h
  have hhalf : 1/2 ≤ D 0 := by
    have hσ₀ : 0 ≤ σ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : σ 0 ≤ 1/2
    · dsimp only [D]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      linarith
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))
  have hdpos : 0 < D 0 := by linarith
  have hMass : σ 0 ≤ D 0 := le_add_of_nonneg_right (Real.smoothTransition.nonneg _)
  have hderD : |dD| ≤ (1+2*C)*|dσ| := by
    dsimp only [dD]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := abs_sub (1:ℝ) (2*deriv Real.smoothTransition (2-2*σ 0))
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith [htr (2-2*σ 0)]
  have hσeq (t : ℝ) : (∑ᶠ z, centreNumerator r (M t) z) = σ t := by
    have hs : support (centreNumerator r (M t)) ⊆ U := by
      intro y hy
      by_contra hn
      apply hy
      apply centreNumerator_zero
      rw [hS _ (Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)) y
        (fun hy => hn (Finset.mem_union_right _ hy))]
      norm_num
    rw [finsum_eq_sum_of_support_subset _ hs,← Finset.sum_coe_sort]
    change (∑ i : U, centreNumerator r (M t) i.1) = ∑ i : U, (a t i)^2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [centreNumerator,a,score,scoreCutoff]
    norm_num
  have hval (t : ℝ) (i : U) : centreSelect r (M t) i.1 = (a t i)^2/D t := by
    unfold centreSelect
    rw [hσeq t]
    change centreNumerator r (M t) i.1 / D t = _
    congr 1
    simp only [centreNumerator,a,score,scoreCutoff]
    norm_num
  have hdval (i : U) : Dd J (fun Q => centreSelect r Q i.1) P =
      2*a 0 i*da i/D 0-(a 0 i)^2*dD/(D 0)^2 := by
    have h := ((ha i).pow 2).div hD hdpos.ne'
    have hq : (fun t => (a t i)^2/D t) = fun t => centreSelect r (M t) i.1 :=
      (funext fun t => hval t i).symm
    change HasDerivAt (fun t => (a t i)^2/D t) _ 0 at h
    rw [hq] at h
    change deriv (fun t : ℝ => centreSelect r (M t) i.1) 0 = _
    refine h.deriv.trans ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  let F := fun i => (Dd J (fun Q => centreSelect r Q i) P)^2/centreSelect r P i
  have hFi (i : U) : F i.1 = (2*a 0 i*da i/D 0-(a 0 i)^2*dD/(D 0)^2)^2/((a 0 i)^2/D 0) := by
    have h := hval 0 i
    simp only [M,zero_smul,add_zero] at h
    change (Dd J (fun Q => centreSelect r Q i.1) P)^2/centreSelect r P i.1 = _
    rw [hdval,h]
  have hFt : (∑ i : T, F i.1) ≤ ∑ i : U, F i.1 := by
    rw [Finset.sum_coe_sort (f := F),Finset.sum_coe_sort (f := F)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ =>
      div_nonneg (sq_nonneg _) (centreSelect_nonneg ..))
  have hfisher := terminalSquare_fisher (a 0) da hhalf hMass (show 0 ≤ 1+2*C by positivity) hderD
  refine hFt.trans ?_
  simp_rw [hFi]
  refine hfisher.trans ?_
  let V := Finset.univ.filter (fun i : U => centreScore r P i.1 ∈ Icc 0.58 0.69)
  have hcard : V.card ≤ N := card_scoreTransition_le hr (by norm_num) P hP U h₄ hN
  have hzero (i : U) (hi : i ∉ V) : da i = 0 := by
    have hp : centreScore r P i.1 < 0.58 ∨ 0.69 < centreScore r P i.1 := by
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    dsimp only [da]
    rw [deriv_scoreCutoff_zero (by norm_num) hp,zero_mul]
  have hbound (i : U) : (da i)^2 ≤ (B*(D₀))^2 := by
    refine sq_le_sq.mpr ((show |da i| ≤ B*(D₀) from ?_).trans (le_abs_self _))
    dsimp only [da]
    rw [abs_mul]
    exact mul_le_mul (hcut _) (hscore i.1) (abs_nonneg _) hB
  have he : (∑ i : U, (da i)^2) ≤ (N:ℝ)*(B*(D₀))^2 := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => by rw [hzero i hi,zero_pow (by decide : 2 ≠ 0)])]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ V) => hbound i)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem centreSelect_fisher {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    (P : X →₀ ℝ) (hP : IsProb P) (x y : X) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C) (T : Finset X) :
    (∑ i : T, (Dd (jump x y) (fun Q => centreSelect r Q i.1) P)^2/centreSelect r P i.1) ≤
      (16+16*(1+2*C)^2)*(N:ℝ)*(B*(dist x y/r))^2 :=
  centreSelect_fisher_of_score_bound hr h₂ h₄ hN P hP x y (centreWindow_diff_le hr x y) hB hC hcut htr T

end Bost.LocallyCompact

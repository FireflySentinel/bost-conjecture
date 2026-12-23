module

public import Bost.LocallyCompact.CosetFitStationarity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Bost.LocallyCompact

variable {I : Type*} [Fintype I] [Nonempty I]

def softWeights (Λ : ℝ) (w : I → ℝ) (p : I × Bool) : ℝ :=
  Real.exp (if p.2 then Λ*w p.1 else -Λ*w p.1) /
    (∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i)))

def signedCoordinate (v : I → ℝ) (p : I × Bool) : ℝ := if p.2 then v p.1 else -v p.1

theorem softWeights_nonneg (Λ : ℝ) (w : I → ℝ) (p : I × Bool) : 0 ≤ softWeights Λ w p :=
  div_nonneg (Real.exp_nonneg _) (softMaximum_sum_pos Λ w).le

theorem softWeights_sum (Λ : ℝ) (w : I → ℝ) : ∑ p, softWeights Λ w p = 1 := by
  simp only [softWeights, ← Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false]
  exact div_self (softMaximum_sum_pos Λ w).ne'

def covarianceForm {J : Type*} [Fintype J] (P : J → ℝ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (∑ j, P j*u j*v j) - (∑ j, P j*u j)*(∑ j, P j*v j))
    (fun u v z => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring)
    (fun c u z => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (P _) c, mul_assoc c,
      ← Finset.mul_sum]; ring)
    (fun u v z => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (P _) c,
      mul_left_comm (P _ * u _) c, ← Finset.mul_sum]; ring)

theorem covarianceForm_nonneg {J : Type*} [Fintype J] (P : J → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hs : ∑ j, P j = 1) (v : J → ℝ) : 0 ≤ covarianceForm P v v := by
  let a := ∑ j, P j*v j
  have he : covarianceForm P v v = ∑ j, P j*(v j-a)^2 := by
    change (∑ j, P j*v j*v j) - a*a = _
    have hin (j : J) : P j * (v j-a)^2 = P j*v j*v j - 2*a*(P j*v j)+a^2*P j := by ring
    simp_rw [hin]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
    change (∑ j, P j*v j*v j) - a*a = _ - 2*a*a + a^2*1
    ring
  rw [he]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hP j) (sq_nonneg _)

theorem covarianceForm_symm {J : Type*} [Fintype J] (P u v : J → ℝ) :
    covarianceForm P u v = covarianceForm P v u := by
  change (∑ j, P j*u j*v j) - (∑ j, P j*u j)*(∑ j, P j*v j) =
    (∑ j, P j*v j*u j) - (∑ j, P j*v j)*(∑ j, P j*u j)
  simp_rw [mul_right_comm (P _)]
  rw [mul_comm (∑ j, P j*u j)]

theorem covarianceForm_le_sq {J : Type*} [Fintype J] (P : J → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hs : ∑ j, P j = 1) (v : J → ℝ) {K : ℝ} (hK : ∀ j, |v j| ≤ K) : covarianceForm P v v ≤ K^2 := by
  change (∑ j, P j*v j*v j) - (∑ j, P j*v j)*(∑ j, P j*v j) ≤ _
  calc
    _ ≤ ∑ j, P j*v j*v j := sub_le_self _ (mul_self_nonneg _)
    _ ≤ ∑ j, P j*K^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa using (hK j).trans (le_abs_self K))) (hP j)
    _ = K^2 := by rw [← Finset.sum_mul, hs, one_mul]

omit [Nonempty I] in
private theorem denominator_signed (Λ : ℝ) (w : I → ℝ) :
    (∑ p : I × Bool, Real.exp (Λ*signedCoordinate w p)) =
      ∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i)) := by
  rw [Fintype.sum_prod_type]
  simp [signedCoordinate, mul_neg, neg_mul]

omit [Nonempty I] in
theorem softMaximumGradient_signed (Λ : ℝ) (w v : I → ℝ) :
    softMaximumGradient Λ w v = ∑ p, softWeights Λ w p*signedCoordinate v p := by
  rw [Fintype.sum_prod_type]
  unfold softMaximumGradient
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [softWeights, signedCoordinate, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem hasDerivAt_softWeights_line (Λ : ℝ) (w v : I → ℝ) (p : I × Bool) :
    HasDerivAt (fun t : ℝ => softWeights Λ (w+t • v) p)
      (Λ * (signedCoordinate v p - softMaximumGradient Λ w v) * softWeights Λ w p) 0 := by
  let Z (w : I → ℝ) := ∑ j : I × Bool, Real.exp (Λ*signedCoordinate w j)
  have hZ : 0 < Z w := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hn (q : I × Bool) : HasDerivAt (fun t : ℝ => Real.exp (Λ*signedCoordinate (w+t • v) q))
      (Real.exp (Λ*signedCoordinate w q)*(Λ*signedCoordinate v q)) 0 := by
    have h : (fun t : ℝ => signedCoordinate (w+t • v) q) =
        fun t : ℝ => signedCoordinate w q+t*signedCoordinate v q := by
      funext t
      rcases q with ⟨i,b⟩
      cases b <;> simp [signedCoordinate] ; ring
    rw [show (fun t : ℝ => Real.exp (Λ*signedCoordinate (w+t • v) q)) =
        fun t => Real.exp (Λ*(signedCoordinate w q+t*signedCoordinate v q)) from
      congrArg (fun (f : ℝ → ℝ) t => Real.exp (Λ * f t)) h]
    have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (signedCoordinate v q)).const_add (signedCoordinate w q)
    simpa using (hh.const_mul Λ).exp
  have hz : HasDerivAt (fun t : ℝ => Z (w+t • v))
      (∑ j : I × Bool, Real.exp (Λ*signedCoordinate w j)*(Λ*signedCoordinate v j)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hn j
  have h := (hn p).div hz (by simpa using hZ.ne')
  have hh (u : I → ℝ) (j : I × Bool) : softWeights Λ u j = Real.exp (Λ*signedCoordinate u j)/Z u := by
    change softWeights Λ u j = _ / (∑ k, Real.exp (Λ*signedCoordinate u k))
    rw [denominator_signed]
    rcases j with ⟨i,b⟩
    cases b <;> simp [softWeights, signedCoordinate, neg_mul]
  simp_rw [softMaximumGradient_signed, hh]
  convert h using 1
  simp only [zero_smul, add_zero]
  have H : (∑ j : I × Bool, Real.exp (Λ * signedCoordinate w j) / Z w * signedCoordinate v j) =
      (∑ j : I × Bool, Real.exp (Λ * signedCoordinate w j) * signedCoordinate v j) / Z w := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  have he (j : I × Bool) : Real.exp (Λ*signedCoordinate w j)*(Λ*signedCoordinate v j) =
      Λ*(Real.exp (Λ*signedCoordinate w j)*signedCoordinate v j) := by ring
  simp_rw [he, ← Finset.mul_sum]
  field_simp [hZ.ne']

theorem hasDerivAt_softMaximumGradient_line (Λ : ℝ) (w u v : I → ℝ) :
    HasDerivAt (fun t : ℝ => softMaximumGradient Λ (w+t • u) v)
      (Λ * covarianceForm (softWeights Λ w) (signedCoordinate u) (signedCoordinate v)) 0 := by
  simp_rw [softMaximumGradient_signed]
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun p _ =>
    (hasDerivAt_softWeights_line Λ w u p).mul_const (signedCoordinate v p)) using 1
  change Λ * ((∑ j, softWeights Λ w j * signedCoordinate u j * signedCoordinate v j) -
      (∑ j, softWeights Λ w j * signedCoordinate u j)*(∑ j, softWeights Λ w j * signedCoordinate v j)) = _
  have he (j : I × Bool) : Λ*(signedCoordinate u j - ∑ p, softWeights Λ w p * signedCoordinate u p) *
      softWeights Λ w j * signedCoordinate v j = Λ*(softWeights Λ w j * signedCoordinate u j * signedCoordinate v j -
      (∑ p, softWeights Λ w p * signedCoordinate u p)*(softWeights Λ w j * signedCoordinate v j)) := by ring
  simp_rw [softMaximumGradient_signed, he, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]

theorem contDiff_softMaximumGradient (Λ : ℝ) (v : I → ℝ) :
    ContDiff ℝ ∞ (fun w : I → ℝ => softMaximumGradient Λ w v) := by
  unfold softMaximumGradient
  have hN : ContDiff ℝ ∞ (fun w : I → ℝ =>
      ∑ i, (Real.exp (Λ*w i)-Real.exp (-Λ*w i))*v i) := by fun_prop
  have hD : ContDiff ℝ ∞ (fun w : I → ℝ =>
      ∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i))) := by fun_prop
  exact hN.div hD (fun w => (softMaximum_sum_pos Λ w).ne')

theorem hasDerivAt_softMaximumGradient_comp (Λ : ℝ) (v : I → ℝ) {x : ℝ}
    {W : ℝ → (I → ℝ)} {u : I → ℝ} (hW : HasDerivAt W u x) :
    HasDerivAt (fun t => softMaximumGradient Λ (W t) v)
      (Λ * covarianceForm (softWeights Λ (W x)) (signedCoordinate u) (signedCoordinate v)) x := by
  let F := fun w : I → ℝ => softMaximumGradient Λ w v
  have hF := ((contDiff_softMaximumGradient Λ v).differentiable (by simp) (W x)).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => W x+t • u) u 0 := by
    have hd := (hasDerivAt_id (0:ℝ)).smul_const u
    simpa using hd.const_add (W x)
  have hF' : HasFDerivAt F (fderiv ℝ F (W x)) ((fun t : ℝ => W x+t • u) 0) := by
    simpa only [zero_smul, add_zero] using hF
  have H := hF'.comp_hasDerivAt (0:ℝ) h
  have E := hasDerivAt_softMaximumGradient_line Λ (W x) u v
  have he := H.unique E
  rw [← he]
  exact hF.comp_hasDerivAt x hW

theorem softMaximum_hessian_bounds {Λ : ℝ} (hΛ : 0 ≤ Λ) (w v : I → ℝ) {K : ℝ} (hK : ∀ i, |v i| ≤ K) :
    0 ≤ Λ * covarianceForm (softWeights Λ w) (signedCoordinate v) (signedCoordinate v) ∧
      Λ * covarianceForm (softWeights Λ w) (signedCoordinate v) (signedCoordinate v) ≤ Λ*K^2 := by
  have h := covarianceForm_nonneg (softWeights Λ w) (softWeights_nonneg Λ w) (softWeights_sum Λ w)
    (signedCoordinate v)
  refine ⟨mul_nonneg hΛ h, mul_le_mul_of_nonneg_left (covarianceForm_le_sq (softWeights Λ w)
    (softWeights_nonneg Λ w) (softWeights_sum Λ w) (signedCoordinate v) (fun p => ?_)) hΛ⟩
  rcases p with ⟨i,b⟩
  cases b <;> simpa [signedCoordinate] using hK i

end Bost.LocallyCompact

module

public import Bost.LocallyCompact.SoftMaximumHessian

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem entropy_fit_fisher_of_hasDerivAt {Λ : ℝ} (hΛ : 0 < Λ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    {p : ℝ → (I → ℝ)} {q : ℝ → (J → ℝ)} {x : ℝ} {dp : I → ℝ} {dq : J → ℝ}
    {K : ℝ} (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x)
    (hprob : ∀ t, q t ∈ probabilityWeights J)
    (hmin : ∀ t, IsMinOn (entropicObjective Λ T (p t)) (probabilityWeights J) (q t))
    (hK : ∀ i, |dp i| ≤ K) : (∑ j, (dq j)^2 / q x j) ≤ (Λ*K/2)^2 := by
  have hpos := entropy_fit_pos hΛ T (p x) (q x) (hprob x) (hmin x)
  have hi (i : J) : HasDerivAt (fun t => q t i) (dq i) x :=
    (ContinuousLinearMap.proj i : (J → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x hq
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
  have heq : (fun t => ∑ j, q t j) = fun _ => (1:ℝ) := funext fun t => (hprob t).2
  rw [heq] at hs
  have hsum : ∑ i, dq i = 0 := by simpa using hs.deriv.symm
  have hlog : HasDerivAt (fun t => (∑ j, Real.log (q t j)*dq j)/Λ)
      ((∑ j, (dq j)^2 / q x j)/Λ) x := by
    apply HasDerivAt.div_const
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
    convert ((hi j).log (hpos j).ne').mul_const (dq j) using 1
    rw [div_mul_eq_mul_div, pow_two]
  have hT := T.continuous_of_finiteDimensional
  let L : (J → ℝ) →L[ℝ] (I → ℝ) := ⟨T,hT⟩
  have hchart : HasDerivAt (fun t => T (q t)-p t) (T dq-dp) x :=
    (L.hasFDerivAt.comp_hasDerivAt x hq).sub hp
  have hsoft := hasDerivAt_softMaximumGradient_comp Λ (T dq) hchart
  have H := hsoft.add hlog
  have hzero : (fun t => softMaximumGradient Λ (T (q t)-p t) (T dq) +
      (∑ j, Real.log (q t j)*dq j)/Λ) = fun _ => (0:ℝ) := funext fun t =>
    entropy_fit_stationarity hΛ T (p t) (q t) (hprob t) (hmin t) dq hsum
  change HasDerivAt (fun t => softMaximumGradient Λ (T (q t)-p t) (T dq) +
      (∑ j, Real.log (q t j)*dq j)/Λ) _ x at H
  rw [hzero] at H
  have hD := H.unique (hasDerivAt_const x (0:ℝ))
  let W := softWeights Λ (T (q x)-p x)
  let C := covarianceForm W
  let a := signedCoordinate (T dq)
  let b := signedCoordinate dp
  have hsub : signedCoordinate (T dq-dp) = a-b := by
    funext i
    rcases i with ⟨j,s⟩
    cases s <;> simp [signedCoordinate,a,b] ; ring
  rw [hsub] at hD
  change Λ*C (a-b) a + (∑ j, (dq j)^2/q x j)/Λ = 0 at hD
  have hsymm : C b a = C a b := covarianceForm_symm W b a
  rw [map_sub, LinearMap.sub_apply, hsymm, mul_sub] at hD
  let D := Λ • C
  have hJ (v : I × Bool → ℝ) : 0 ≤ D v v := mul_nonneg hΛ.le
    (covarianceForm_nonneg W (softWeights_nonneg _ _) (softWeights_sum _ _) v)
  have hbox : D b b ≤ Λ*K^2 := (softMaximum_hessian_bounds hΛ.le (T (q x)-p x) dp hK).2
  apply fisher_bound_of_stationarity Λ hΛ D hJ (fun u v => congrArg (Λ*·) (covarianceForm_symm W u v)) a b _ K _ hbox
  change Λ*C a a + (∑ j, (dq j)^2/q x j)/Λ = Λ*C a b
  linarith only [hD]

end Bost.LocallyCompact

module

public import Bost.LocallyCompact.SoftMaximumHessian
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def entropyMinimizer (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) : J → ℝ :=
  (exists_entropyMinimizer Λ T p).choose

theorem entropyMinimizer_mem (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) :
    entropyMinimizer Λ T p ∈ probabilityWeights J :=
  (exists_entropyMinimizer Λ T p).choose_spec.1

theorem entropyMinimizer_isMinOn (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) :
    IsMinOn (entropicObjective Λ T p) (probabilityWeights J) (entropyMinimizer Λ T p) :=
  (exists_entropyMinimizer Λ T p).choose_spec.2

def scoreGradientLinear (Λ : ℝ) (w : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun := softMaximumGradient Λ w
  map_add' a b := by
    simp only [softMaximumGradient, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' a b := by
    change (∑ i, (Real.exp (Λ*w i)-Real.exp (-Λ*w i))*(a*b i)) / _ = a * (_ / _)
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum, mul_div_assoc]

def scoreFitGradient (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) :
    (J → ℝ) →ₗ[ℝ] ℝ :=
  scoreGradientLinear Λ (T q-p) ∘ₗ T +
    Λ⁻¹ • ∑ j : J, Real.log (q j) • LinearMap.proj j

omit [Nonempty I] [Nonempty J] in
@[simp] theorem scoreFitGradient_apply (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (p : I → ℝ) (q v : J → ℝ) :
    scoreFitGradient Λ T p q v =
      softMaximumGradient Λ (T q-p) (T v) + (∑ j, Real.log (q j)*v j)/Λ := by
  simp only [scoreFitGradient, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul,
    scoreGradientLinear, LinearMap.coe_mk, AddHom.coe_mk, div_eq_inv_mul]

omit [Nonempty J] in
theorem entropy_isMinOn_of_critical {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ)
    (hq : q ∈ probabilityWeights J) (hpos : ∀ i, 0 < q i)
    (hcrit : ∀ v : J → ℝ, (∑ i, v i) = 0 → scoreFitGradient Λ T p q v = 0) :
    IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q := by
  intro y hy
  let v := y-q
  have hv : ∑ i, v i = 0 := by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, hy.2, hq.2, sub_self]
  let f := entropicObjective Λ T p
  let g := fun t : ℝ => q+t • v
  have hcv := (strictConvexOn_entropicObjective hΛ T p).convexOn
  have hcg : ConvexOn ℝ (g ⁻¹' probabilityWeights J) (f ∘ g) := by
    have haff (a b x y : ℝ) (hab : a+b=1) : g (a • x+b • y) = a • g x+b • g y := by
      change q+(a*x+b*y) • v = a • (q+x • v)+b • (q+y • v)
      rw [add_smul, smul_add, smul_add, ← mul_smul, ← mul_smul,
        add_add_add_comm, ← add_smul a b, hab, one_smul]
    refine ⟨fun x hx y hy a b ha hb hab => ?_,fun x hx y hy a b ha hb hab => ?_⟩
    · change g _ ∈ probabilityWeights J
      rw [haff _ _ _ _ hab]
      exact hcv.1 hx hy ha hb hab
    · change f (g _) ≤ _
      rw [haff _ _ _ _ hab]
      exact hcv.2 hx hy ha hb hab
  have hz : g 0 = q := by simp [g]
  have ho : g 1 = y := by simp [g,v]
  have hd : HasDerivAt (f ∘ g) 0 0 := by
    have H := (hasDerivAt_softMaximum_line hΛ (T q-p) (T v)).add
      ((hasDerivAt_negativeEntropy_line q v hpos).div_const Λ)
    have H₀ := hcrit v hv
    rw [scoreFitGradient_apply] at H₀
    have hlog : (∑ i, (Real.log (q i)+1)*v i) = ∑ i, Real.log (q i)*v i := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, hv, add_zero]
    rw [hlog,H₀] at H
    have HH : f ∘ g = fun x => softMaximum Λ (T q-p+x • T v) + negativeEntropy (q+x • v)/Λ := by
      funext x
      simp only [Function.comp_def, f, g, entropicObjective, map_add, map_smul,
        add_sub_right_comm]
    rw [HH]
    exact H
  have hz' : 0 ∈ g ⁻¹' probabilityWeights J := by simpa only [mem_preimage,hz] using hq
  have ho' : 1 ∈ g ⁻¹' probabilityWeights J := by simpa only [mem_preimage,ho] using hy
  have h := hcg.le_slope_of_hasDerivAt hz' ho' zero_lt_one hd
  simpa [slope_def_field, Function.comp_def, hz, ho, f, sub_nonneg] using h

def scoreFitEquations (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (x : (I → ℝ) × ((J → ℝ) × ℝ)) : (J → ℝ) × ℝ :=
  (fun i => scoreFitGradient Λ T x.1 x.2.1 (Pi.single i 1)-x.2.2, (∑ i, x.2.1 i)-1)

theorem scoreFitEquations_eq_zero_of_min {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ)
    (hq : q ∈ probabilityWeights J) (hmin : IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q)
    (j : J) :
    scoreFitEquations Λ T (p,q,scoreFitGradient Λ T p q (Pi.single j 1)) = 0 := by
  classical
  refine Prod.ext (funext fun i => ?_) (by simp [scoreFitEquations,hq.2])
  let v : J → ℝ := Pi.single i 1 - Pi.single j 1
  have hz : ∑ k, v k = 0 := by
    simp [v, Pi.sub_apply, Finset.sum_sub_distrib]
  have hs := entropy_fit_stationarity hΛ T p q hq hmin _ hz
  change scoreFitGradient Λ T p q (Pi.single i 1) -
    scoreFitGradient Λ T p q (Pi.single j 1) = 0
  rw [← map_sub]
  exact (scoreFitGradient_apply Λ T p q v).trans hs

omit [Nonempty J] in
theorem entropy_isMinOn_of_scoreFitEquations {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) (c : ℝ)
    (hq : ∀ i, 0 < q i) (hzero : scoreFitEquations Λ T (p,q,c) = 0) :
    IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q := by
  classical
  have hsum : ∑ i, q i = 1 := sub_eq_zero.mp (congrArg Prod.snd hzero)
  apply entropy_isMinOn_of_critical hΛ T p q ⟨fun i => (hq i).le,hsum⟩ hq
  intro v hv
  have hsingle (i : J) : scoreFitGradient Λ T p q (Pi.single i 1) = c :=
    sub_eq_zero.mp (congrFun (congrArg Prod.fst hzero) i)
  have he : v = ∑ j : J, v j • Pi.single j 1 := by
    ext i
    simp [Pi.single_apply, mul_ite]
  calc
    scoreFitGradient Λ T p q v = ∑ j : J, v j * c := by
      conv_lhs => rw [he]
      simp only [map_sum, map_smul, smul_eq_mul, hsingle]
    _ = 0 := by rw [← Finset.sum_mul, hv, zero_mul]

end Bost.LocallyCompact

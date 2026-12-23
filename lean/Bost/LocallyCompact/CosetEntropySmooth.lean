module

public import Bost.LocallyCompact.CosetEntropyCritical
public import Bost.LocallyCompact.CosetFisher
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical ContDiff

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Nonempty J] in
private theorem contDiffAt_scoreFitEquations (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (p : I → ℝ) (q : J → ℝ) (c : ℝ) (hq : ∀ i, 0 < q i) :
    ContDiffAt ℝ ∞ (scoreFitEquations Λ T) (p,q,c) := by
  let L : (J → ℝ) →L[ℝ] (I → ℝ) := ⟨T,T.continuous_of_finiteDimensional⟩
  have hbase : ContDiff ℝ ∞ (fun x : (I → ℝ) × ((J → ℝ) × ℝ) => L x.2.1-x.1) := by fun_prop
  change ContDiffAt ℝ ∞ (fun x : (I → ℝ) × ((J → ℝ) × ℝ) =>
      (fun i => scoreFitGradient Λ T x.1 x.2.1 (Pi.single i 1)-x.2.2, (∑ i, x.2.1 i)-1)) (p,q,c)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have hG := (contDiff_softMaximumGradient Λ (L (Pi.single i 1))).comp hbase
    have hlog : ContDiffAt ℝ ∞ (fun x : (I → ℝ) × ((J → ℝ) × ℝ) => Real.log (x.2.1 i)) (p,q,c) := by
      apply ContDiffAt.log
      · fun_prop
      · exact (hq i).ne'
    simp only [scoreFitGradient_apply]
    have hcoord (v : J → ℝ) : (∑ j, Real.log (v j) * (Pi.single i (1:ℝ) : J → ℝ) j) = Real.log (v i) := by
      simp [Pi.single_apply, mul_ite]
    simp_rw [hcoord]
    exact (hG.contDiffAt.add (hlog.div_const Λ)).sub (by fun_prop)
  · fun_prop

private def signedLinear : (I → ℝ) →ₗ[ℝ] (I × Bool → ℝ) where
  toFun := signedCoordinate
  map_add' u v := by
    ext ⟨i,s⟩
    cases s <;> simp [signedCoordinate,add_comm]
  map_smul' a v := by
    ext ⟨i,s⟩
    cases s <;> simp [signedCoordinate,mul_neg]

omit [Nonempty J] in
private theorem scoreFit_derivative_coordinate {Λ : ℝ} (_ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) (c : ℝ) (hq : ∀ i, 0 < q i)
    (v : J → ℝ) (d : ℝ) (i : J) :
    (fderiv ℝ (scoreFitEquations Λ T) (p,q,c) (0,v,d)).1 i =
      Λ * covarianceForm (softWeights Λ (T q-p)) (signedCoordinate (T v))
        (signedCoordinate (T (Pi.single i 1))) + (v i / q i)/Λ-d := by
  let F := scoreFitEquations Λ T
  let u : (I → ℝ) × ((J → ℝ) × ℝ) := (p,q,c)
  let y : (I → ℝ) × ((J → ℝ) × ℝ) := (0,v,d)
  let H : ((J → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hF := ((contDiffAt_scoreFitEquations Λ T p q c hq).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => u+t • y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const y).const_add u)
  have hu : (fun t : ℝ => u+t • y) 0 = u := by simp
  have hD : HasFDerivAt (H ∘ F) (H ∘L fderiv ℝ F u) ((fun t : ℝ => u+t • y) 0) := by
    rw [hu]
    exact H.hasFDerivAt.comp u hF
  have HD := hD.comp_hasDerivAt 0 hline
  have hlog : HasDerivAt (fun t : ℝ => Real.log (q i+t*v i)) (v i/q i) 0 := by
    have hq' : q i + (0:ℝ)*v i ≠ 0 := by simpa using (hq i).ne'
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (q i)).log hq'
  have hlin := ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c
  have hG := ((hasDerivAt_softMaximumGradient_line Λ (T q-p) (T v)
    (T (Pi.single i 1))).add (hlog.div_const Λ)).sub hlin
  have he (t : ℝ) : H (F (u+t • y)) =
      softMaximumGradient Λ (T q-p+t • T v) (T (Pi.single i 1)) +
        Real.log (q i+t*v i)/Λ-(c+t*d) := by
    change scoreFitGradient Λ T (p+t • (0 : I → ℝ)) (q+t • v) (Pi.single i 1) - (c+t*d) = _
    simp only [scoreFitGradient_apply, smul_zero, add_zero, map_add, map_smul, add_sub_right_comm]
    congr 2
    simp [Pi.single_apply, mul_ite]
  have hC : HasDerivAt (fun t : ℝ => H (F (u+t • y)))
      (Λ * covarianceForm (softWeights Λ (T q-p)) (signedCoordinate (T v))
        (signedCoordinate (T (Pi.single i 1))) + (v i / q i)/Λ-d) 0 := by
    rw [funext he]
    change HasDerivAt (fun x : ℝ =>
      softMaximumGradient Λ (T q-p+x • T v) (T (Pi.single i 1)) +
        Real.log (q i+x*v i)/Λ-(c+x*d)) _ 0 at hG
    simpa only [one_mul] using hG
  exact HD.unique hC

omit [Nonempty J] in
private theorem scoreFit_derivative_sum (Λ : ℝ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) (c : ℝ) (hq : ∀ i, 0 < q i)
    (v : J → ℝ) (d : ℝ) :
    (fderiv ℝ (scoreFitEquations Λ T) (p,q,c) (0,v,d)).2 = ∑ i, v i := by
  let F := scoreFitEquations Λ T
  let u : (I → ℝ) × ((J → ℝ) × ℝ) := (p,q,c)
  let y : (I → ℝ) × ((J → ℝ) × ℝ) := (0,v,d)
  let H : ((J → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  have hF := ((contDiffAt_scoreFitEquations Λ T p q c hq).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => u+t • y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const y).const_add u)
  have hu : (fun t : ℝ => u+t • y) 0 = u := by simp
  have hD : HasFDerivAt (H ∘ F) (H ∘L fderiv ℝ F u) ((fun t : ℝ => u+t • y) 0) := by
    rw [hu]
    exact H.hasFDerivAt.comp u hF
  have HD := hD.comp_hasDerivAt 0 hline
  have hG := (((hasDerivAt_id' (0:ℝ)).mul_const (∑ i, v i)).const_add (∑ i, q i)).sub_const 1
  have he (t : ℝ) : H (F (u+t • y)) = (∑ i, q i)+t*(∑ i, v i)-1 := by
    change (∑ i, (q+t • v) i)-1 = _
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hC : HasDerivAt (fun t : ℝ => H (F (u+t • y))) (∑ i, v i) 0 := by
    rw [funext he]
    simpa only [one_mul] using hG
  exact HD.unique hC

private theorem scoreFit_derivative_invertible {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) (c : ℝ) (hq : ∀ i, 0 < q i) :
    (fderiv ℝ (scoreFitEquations Λ T) (p,q,c) ∘L .inr ℝ _ _).IsInvertible := by
  let D := fderiv ℝ (scoreFitEquations Λ T) (p,q,c) ∘L ContinuousLinearMap.inr ℝ _ _
  have hI : Function.Injective D := (injective_iff_map_eq_zero D).mpr fun ⟨v,d⟩ hzero => by
    change fderiv ℝ (scoreFitEquations Λ T) (p,q,c) (0,v,d) = 0 at hzero
    let W := softWeights Λ (T q-p)
    let C := covarianceForm W (signedCoordinate (T v)) ∘ₗ signedLinear ∘ₗ T
    have hz₁ (i : J) : Λ*C (Pi.single i 1)+(v i/q i)/Λ-d = 0 :=
      (scoreFit_derivative_coordinate hΛ T p q c hq v d i).symm.trans
        (congrFun (congrArg Prod.fst hzero) i)
    have hz₂ : ∑ i, v i = 0 :=
      (scoreFit_derivative_sum Λ T p q c hq v d).symm.trans (congrArg Prod.snd hzero)
    have hsingle : (∑ j : J, v j • Pi.single j 1) = v := by
      ext i
      simp [Pi.single_apply, mul_ite]
    have hC : ∑ i, v i * C (Pi.single i 1) = covarianceForm W (signedCoordinate (T v)) (signedCoordinate (T v)) := by
      simp_rw [← smul_eq_mul, ← map_smul C, ← map_sum C, hsingle]
      rfl
    have henergy := Finset.sum_congr (s₁ := (Finset.univ : Finset J)) rfl
      (fun i _ => congrArg (v i * ·) (hz₁ i))
    have hterm (i : J) : v i * (Λ*C (Pi.single i 1)+(v i/q i)/Λ-d) =
        Λ*(v i * C (Pi.single i 1)) + (v i)^2 / (Λ*q i)-d*v i := by ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hC, hz₂, mul_zero, sub_zero, Finset.sum_const_zero] at henergy
    have hquad := mul_nonneg hΛ.le (covarianceForm_nonneg W
      (softWeights_nonneg _ _) (softWeights_sum _ _) (signedCoordinate (T v)))
    have hnonneg (i : J) : 0 ≤ (v i)^2 / (Λ*q i) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hΛ.le (hq i).le)
    have huv : v = 0 := funext fun i => by
      have hi := Finset.single_le_sum (f := fun i => (v i)^2 / (Λ*q i))
        (fun j _ => hnonneg j) (Finset.mem_univ i)
      have hsum : (∑ i, (v i)^2 / (Λ*q i)) ≤ 0 := by linarith only [henergy,hquad]
      have hzero : (v i)^2 / (Λ*q i) = 0 := le_antisymm (hi.trans hsum) (hnonneg i)
      have hh : (v i)^2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (mul_pos hΛ (hq i)).ne'
      simpa using hh
    obtain ⟨i⟩ := (inferInstance : Nonempty J)
    have hz := hz₁ i
    simp only [huv, Pi.zero_apply, zero_div, add_zero, sub_eq_zero] at hz
    have hzeroCoordinate : signedCoordinate (0 : I → ℝ) = 0 := map_zero signedLinear
    have hd : Λ*C (Pi.single i 1) = 0 := by simp [C,huv,hzeroCoordinate]
    exact Prod.ext huv (hz.symm.trans hd)
  have hS : Function.Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hI
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv, rfl⟩

theorem contDiff_entropyMinimizer {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) : ContDiff ℝ ∞ (entropyMinimizer Λ T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let q := entropyMinimizer Λ T p
  let F := scoreFitEquations Λ T
  let j : J := Classical.arbitrary J
  let c := scoreFitGradient Λ T p q (Pi.single j 1)
  have hq := entropyMinimizer_mem Λ T p
  have hmin := entropyMinimizer_isMinOn Λ T p
  have hpos := entropy_fit_pos hΛ T p q hq hmin
  have hcd : ContDiffAt ℝ ∞ F (p,q,c) := contDiffAt_scoreFitEquations Λ T p q c hpos
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := scoreFit_derivative_invertible hΛ T p q c hpos
  let ψ := hcd.implicitFunction hn hi
  have hc := hcd.contDiffAt_implicitFunction hn hi
  have hψ : ψ p = (q,c) := hcd.implicitFunction_apply_self hn hi
  have hF : F (p,q,c) = 0 := scoreFitEquations_eq_zero_of_min hΛ T p q hq hmin j
  have hf : ∀ᶠ x in 𝓝 p, F (x,ψ x) = 0 := by
    simpa only [ψ,hF] using hcd.eventually_apply_implicitFunction hn hi
  have hpos' (i : J) : ∀ᶠ x in 𝓝 p, 0 < (ψ x).1 i := by
    have ht : ContinuousAt (fun x => (ψ x).1 i) p := (continuous_apply i).continuousAt.comp
      hc.continuousAt.fst
    exact continuousAt_const.eventually_lt ht (by simpa only [hψ] using hpos i)
  have hp' : ∀ᶠ x in 𝓝 p, ∀ i, 0 < (ψ x).1 i := by
    exact Filter.eventually_all.2 hpos'
  have he : (fun x => (ψ x).1) =ᶠ[𝓝 p] entropyMinimizer Λ T := by
    filter_upwards [hf,hp'] with x hx hh
    have hm := entropy_isMinOn_of_scoreFitEquations hΛ T x (ψ x).1 (ψ x).2 hh (by simpa using hx)
    have hs : (ψ x).1 ∈ probabilityWeights J := ⟨fun i => (hh i).le,
      sub_eq_zero.mp (congrArg Prod.snd hx)⟩
    exact (strictConvexOn_entropicObjective hΛ T x).eq_of_isMinOn hm
      (entropyMinimizer_isMinOn Λ T x) hs (entropyMinimizer_mem Λ T x)
  exact hc.fst.congr_of_eventuallyEq he.symm

end Bost.LocallyCompact

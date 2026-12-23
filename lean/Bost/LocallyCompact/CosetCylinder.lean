module

public import Bost.LocallyCompact.CosetSmoothing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology

namespace Bost.LocallyCompact

variable {L J : Type*} [Fintype L] [Fintype J]

def cylinderTest (φ : ℝ → ℝ) (b : J → ℝ) (jump : L → J → ℝ) (v : L → ℝ) (j : J) : ℝ :=
  ∫ t, φ t*stepChart b jump v t j

omit [Fintype J] in
private theorem cylinderTest_eq_smoothed (φ : ℝ → ℝ) (b : J → ℝ) (jump : L → J → ℝ)
    (v : L → ℝ) (j : J) :
    cylinderTest φ b jump v j = smoothedChart (fun t => φ (-t)) b jump v 0 j := by
  let f := fun t => φ t*stepChart b jump v t j
  have e : MeasurableEmbedding fun x : ℝ => -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hi := e.integral_map (μ := volume) f
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hi
  simpa only [cylinderTest,smoothedChart,zero_sub,f,Function.comp_def] using hi

omit [Fintype J] in
theorem hasDerivAt_cylinderTest [DecidableEq L] (φ : ℝ → ℝ) (hφ : Continuous φ) (hI : Integrable φ)
    (R : ℝ) (hR : ∀ t ≥ R, φ t = 0) (b : J → ℝ) (jump : L → J → ℝ)
    (v : L → ℝ) (i : L) (j : J) :
    HasDerivAt (fun x => cylinderTest φ b jump (Function.update v i x) j)
      (φ (v i) * (-jump i j)) (v i) := by
  let K := fun t => φ (-t)
  have e := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hK : Integrable K := e.integrable_comp_of_integrable hI
  have hc : Continuous K := hφ.comp continuous_neg
  have hz (t : ℝ) (ht : t ≤ -R) : K t = 0 := hR _ (by linarith)
  simp_rw [cylinderTest_eq_smoothed]
  simpa only [K,zero_sub,neg_neg] using hasDerivAt_smoothedChart_cut K hK hc (-R) hz b jump v 0 i j

omit [Fintype J] in
theorem exists_cylinder_cut_test [DecidableEq L] [DecidableEq J]
    (b : J → ℝ) (before after : L → J) (v : L → ℝ) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ Ioo (-1:ℝ) 0) (hj : ∀ i, before i ≠ after i) (i : L) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Ioo (-1:ℝ) 0 ∧
      ∀ k, HasDerivAt
        (fun x => cylinderTest φ b (fun j => labelJump (before j) (after j)) (Function.update v k x) (before i))
        (if k = i then 1 else 0) (v k) := by
  classical
  let U := Ioo (-1:ℝ) 0 \ (v '' (({i} : Set L)ᶜ))
  have hU : IsOpen U := isOpen_Ioo.sdiff
    ((Set.toFinite _).image v).isClosed
  have hiU : v i ∈ U := by
    refine ⟨hi i, ?_⟩
    rintro ⟨k,hk,h⟩
    exact hk (Set.mem_singleton_iff.mpr (hv h))
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU (v i) hiU
  let f : ContDiffBump (v i) := ⟨r/2,r,by positivity,by linarith⟩
  have hsp : Function.support (f : ℝ → ℝ) ⊆ U := by
    rw [f.support_eq]
    exact hs
  refine ⟨f,f.contDiff,fun x hx => (hsp hx).1,fun k => ?_⟩
  have hD := hasDerivAt_cylinderTest f f.continuous (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    0 (fun t ht => Function.notMem_support.mp (fun h => ((hsp h).1.2.not_ge ht)))
    b (fun j => labelJump (before j) (after j)) v k (before i)
  by_cases hk : k = i
  · subst k
    simpa only [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      labelJump, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hj i),
      zero_sub,neg_neg,mul_one,ite_true] using hD
  · have hf : f (v k) = 0 := Function.notMem_support.mp (fun h => (hsp h).2
      ⟨k,fun h => hk (Set.mem_singleton_iff.mp h),rfl⟩)
    simpa only [hf,zero_mul,ite_eq_right hk] using hD

omit [Fintype J] in
theorem exists_cylinder_cut_test_near [DecidableEq L] [DecidableEq J]
    (b : J → ℝ) (before after : L → J) (v : L → ℝ) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ Ioo (-1:ℝ) 0) (hj : ∀ i, before i ≠ after i) (i : L) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Ioo (-1:ℝ) 0 ∧
      ∀ᶠ w in 𝓝 v, ∀ k, HasDerivAt
        (fun x => cylinderTest φ b (fun j => labelJump (before j) (after j)) (Function.update w k x) (before i))
        (if k = i then 1 else 0) (w k) := by
  classical
  let A := Ioo (-1:ℝ) 0 \ (v '' (({i} : Set L)ᶜ))
  have hA : IsOpen A := isOpen_Ioo.sdiff ((Set.toFinite _).image v).isClosed
  have hiA : v i ∈ A := by
    refine ⟨hi i, ?_⟩
    rintro ⟨k,hk,h⟩
    exact hk (Set.mem_singleton_iff.mpr (hv h))
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hA (v i) hiA
  let f : ContDiffBump (v i) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsupp : Function.support (f : ℝ → ℝ) ⊆ A := by
    rw [f.support_eq]
    exact (Metric.ball_subset_ball (by change r/2 ≤ r; linarith)).trans hs
  let U := ⋂ k, (fun w : L → ℝ => w k) ⁻¹' Metric.ball (v k) (r/4)
  have hU : IsOpen U := isOpen_iInter_of_finite fun k => Metric.isOpen_ball.preimage (continuous_apply k)
  have hvU : v ∈ U := mem_iInter.mpr fun k => Metric.mem_ball_self (by positivity)
  refine ⟨f,f.contDiff,fun t ht => (hsupp ht).1,?_⟩
  filter_upwards [hU.mem_nhds hvU] with w hw
  intro k
  have hw' := mem_iInter.mp hw k
  change dist (w k) (v k) < r/4 at hw'
  have hD := hasDerivAt_cylinderTest f f.continuous (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    0 (fun t ht => Function.notMem_support.mp (fun h => ((hsupp h).1.2.not_ge ht)))
    b (fun j => labelJump (before j) (after j)) w k (before i)
  by_cases hk : k = i
  · subst k
    have h1 : f (w i) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall.mpr hw'.le)
    simpa only [h1,labelJump,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne (hj i),
      zero_sub,neg_neg,mul_one,ite_true] using hD
  · have hki : r ≤ dist (v k) (v i) := by
      apply le_of_not_gt
      intro h
      exact (hs (Metric.mem_ball.mpr h)).2 ⟨k,fun h => hk (Set.mem_singleton_iff.mp h),rfl⟩
    have hzero : f (w k) = 0 := Function.notMem_support.mp (fun hh => by
      rw [f.support_eq] at hh
      have hs := Metric.mem_ball.mp hh
      change dist (w k) (v i) < r/2 at hs
      linarith [dist_triangle (v k) (w k) (v i),dist_comm (v k) (w k)])
    simpa only [hzero,zero_mul,ite_eq_right hk] using hD

end Bost.LocallyCompact

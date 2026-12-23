module

public import Bost.Almost.DiracAnticommutator

@[expose] public noncomputable section

open Set MeasureTheory Filter LinearPMap ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexOrder

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integral_isPositive {f : ℝ → E →L[ℂ] E} {μ : Measure ℝ}
    (hf : Integrable f μ) (hp : ∀ t, (f t).IsPositive) : (∫ t, f t ∂μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let L : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ E x)
  let g : ℝ → ℂ := fun t => L (f t)
  have hg : Integrable g μ := L.integrable_comp hf
  have he : ⟪x,(∫ t,f t ∂μ) x⟫_ℂ = ∫ t,g t ∂μ := (L.integral_comp_comm hf).symm
  have hr (t : ℝ) : 0 ≤ (g t).re := (hp t).re_inner_nonneg_right x
  have hi (t : ℝ) : (g t).im = 0 := by
    have h := (hp t).inner_left_eq_inner_right x x
    change ⟪f t x,x⟫_ℂ = ⟪x,f t x⟫_ℂ at h
    have h' := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) (f t x) x).trans h)
    change -(g t).im = (g t).im at h'
    linarith
  have hRe : 0 ≤ (∫ t,g t ∂μ).re := by
    change 0 ≤ RCLike.re (∫ t,g t ∂μ)
    rw [← integral_re hg]
    exact integral_nonneg hr
  have hIm : (∫ t,g t ∂μ).im = 0 := by
    change RCLike.im (∫ t,g t ∂μ) = 0
    rw [← integral_im hg]
    change (∫ t,(g t).im ∂μ) = 0
    simp only [hi,integral_zero]
  rw [← inner_conj_symm (𝕜 := ℂ) ((∫ t,f t ∂μ) x) x,he]
  constructor
  · apply Complex.ext
    · simp
    · simpa using hIm
  · simpa using hRe

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem antiResolventCorrection_positive (K : E →L[ℂ] E) (hK : K.IsPositive) (t : ℝ) :
    (antiResolventCorrection hT K t).IsPositive := by
  have hR := hK.conj_adjoint (rlam hT t)
  have hG := hK.conj_adjoint (glam hT t)
  change (rlam hT t*K*star (rlam hT t)).IsPositive at hR
  change (glam hT t*K*star (glam hT t)).IsPositive at hG
  rw [(isSelfAdjoint_rlam hT t).star_eq] at hR
  rw [(isSelfAdjoint_glam hT t).star_eq] at hG
  exact (hR.smul_of_nonneg (by exact_mod_cast (show 0 ≤ (1+t^2 : ℝ) by positivity))).add hG

def antiCorrection (K : E →L[ℂ] E) : E →L[ℂ] E :=
  (2/Real.pi) • ∫ t in Ioi (0:ℝ), antiResolventCorrection hT K t

theorem antiCorrection_positive (K : E →L[ℂ] E) (hK : K.IsPositive) :
    (antiCorrection hT K).IsPositive := by
  have h := integral_isPositive (μ := volume.restrict (Ioi (0:ℝ))) (integrable_antiResolventCorrection hT K).integrableOn
    (antiResolventCorrection_positive hT K hK)
  have hr : (0:ℝ) ≤ 2/Real.pi := by positivity
  exact h.smul_of_nonneg (show 0 ≤ ((2/Real.pi:ℝ):ℂ) by exact_mod_cast hr)

theorem antiCorrection_compact (K : E →L[ℂ] E) (hK : IsCompactOperator (K*res hT)) :
    IsCompactOperator (antiCorrection hT K) :=
  (compact_integral_localized (integrable_antiResolventCorrection hT K).integrableOn
    (antiResolventCorrection_compact hT K hK)).smul _

theorem antiCorrection_add (K L : E →L[ℂ] E) :
    antiCorrection hT (K+L) = antiCorrection hT K+antiCorrection hT L := by
  unfold antiCorrection
  rw [← smul_add,← integral_add (integrable_antiResolventCorrection hT K).integrableOn
    (integrable_antiResolventCorrection hT L).integrableOn]
  congr 1
  exact integral_congr_ae (.of_forall (antiResolventCorrection_add hT K L))

variable {Y Z : E →L[ℂ] E} (hY : ∀ x ∈ T.domain, Y x ∈ T.domain)
  (hZ : ∀ x ∈ T.domain, tot T (Y x)+Y (tot T x)=Z x)

include hY hZ in
theorem btr_anticommutator_eq_antiCorrection :
    btr hT*Y+Y*btr hT = antiCorrection hT Z := by
  let A := E →L[ℂ] E
  let F (t : ℝ) := antiResolventCorrection hT Z t
  let L : A := ∫ t in Ioi (0:ℝ), F t
  have hInt : Integrable F := integrable_antiResolventCorrection hT Z
  have hL : Tendsto (fun b : ℝ => ∫ t in 0..b, F t) atTop (𝓝 L) :=
    intervalIntegral_tendsto_integral_Ioi 0 hInt.integrableOn tendsto_id
  let Rm : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip Y
  let Lm : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A Y
  have hI {b : ℝ} (hb : 0 ≤ b) :
      (∫ t in 0..b, F t) = cutoffTransform hT b*Y+Y*cutoffTransform hT b := by
    have hR := (continuous_glam hT).intervalIntegrable (μ := volume) 0 b
    calc
      _ = ∫ t in 0..b, Rm (glam hT t)+Lm (glam hT t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact (glam_anticommutator hT hY hZ t).symm
      _ = _ := by
        rw [intervalIntegral.integral_add (show IntervalIntegrable (fun t => Rm (glam hT t)) volume 0 b from
          (Rm.continuous.comp (continuous_glam hT)).intervalIntegrable 0 b)
          (show IntervalIntegrable (fun t => Lm (glam hT t)) volume 0 b from
          (Lm.continuous.comp (continuous_glam hT)).intervalIntegrable 0 b),
          Rm.intervalIntegral_comp_comm hR,Lm.intervalIntegral_comp_comm hR,cutoffTransform_integral hT hb]
        rfl
  have hEq (x : E) : L x = (Real.pi/2) • (btr hT*Y+Y*btr hT) x := by
    have hx := ((ContinuousLinearMap.apply ℂ E x).continuous.tendsto L).comp hL
    have hy := (cutoffTransform_strong hT (Y x)).add
      ((Y.continuous.tendsto _).comp (cutoffTransform_strong hT x))
    have hx' : Tendsto (fun b => cutoffTransform hT b (Y x)+Y (cutoffTransform hT b x)) atTop (𝓝 (L x)) := by
      refine hx.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      exact congrArg (fun U : A => U x) (hI hb)
    refine (tendsto_nhds_unique hx' hy).trans ?_
    change (Real.pi/2) • btr hT (Y x)+Y ((Real.pi/2) • btr hT x) =
      (Real.pi/2) • (btr hT (Y x)+Y (btr hT x))
    rw [Y.map_smul_of_tower,smul_add]
  have h : L = (Real.pi/2) • (btr hT*Y+Y*btr hT) := ContinuousLinearMap.ext hEq
  change _ = (2/Real.pi) • L
  rw [h,smul_smul,show 2/Real.pi*(Real.pi/2)=1 by field_simp [Real.pi_ne_zero],one_smul]

include hY hZ in
theorem btr_anticommutator_positive_mod_compact (K : E →L[ℂ] E)
    (hK : IsCompactOperator (K*res hT)) (hP : (Z+K).IsPositive) :
    ∃ K' : E →L[ℂ] E, IsCompactOperator K' ∧ (btr hT*Y+Y*btr hT+K').IsPositive := by
  refine ⟨antiCorrection hT K,antiCorrection_compact hT K hK,?_⟩
  rw [btr_anticommutator_eq_antiCorrection hT hY hZ,← antiCorrection_add]
  exact antiCorrection_positive hT _ hP

end Bost.Lafforgue.Dirac

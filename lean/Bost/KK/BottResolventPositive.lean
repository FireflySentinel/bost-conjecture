module

public import Bost.KK.BottResolvent
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RCLike
open scoped InnerProductSpace Topology ComplexOrder

namespace Bost.KK.BottResolvent

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

local notation "Op" => H →L[𝕜] H
local instance : NormedSpace ℝ Op := NormedSpace.restrictScalars ℝ 𝕜 Op

theorem resolvent_positive (P Q R : Op) (r C : ℝ) (hr : 0 ≤ r)
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hsq : (r : 𝕜) • (Q*Q) + R*R = Q)
    (h₁ : ∀ x, -C * ‖Q x‖^2 ≤ 2 * re (inner 𝕜 (R x) (P (Q x))))
    (h₂ : ∀ x, -C * ‖R x‖^2 ≤ 2 * re (inner 𝕜 ((1-(r:𝕜) • Q) x) (P (R x)))) :
    (P*R+R*P+(C:𝕜) • Q).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  constructor
  · rw [IsSelfAdjoint,star_add,star_add,star_mul,star_mul,hP.star_eq,hR.star_eq,
      star_smul,hQ.star_eq,RCLike.star_def,RCLike.conj_ofReal]
    abel
  · intro x
    have hsP : P.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hP
    have hsQ : Q.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hQ
    have hsR : R.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hR
    have heq := congrArg (fun T : Op => re (inner 𝕜 x (T x))) hsq
    change re (inner 𝕜 x ((r:𝕜) • Q (Q x) + R (R x))) = re (inner 𝕜 x (Q x)) at heq
    have hQx : inner 𝕜 x (Q (Q x)) = inner 𝕜 (Q x) (Q x) := (hsQ x (Q x)).symm
    have hRx : inner 𝕜 x (R (R x)) = inner 𝕜 (R x) (R x) := (hsR x (R x)).symm
    rw [inner_add_right,inner_smul_right,map_add,RCLike.re_ofReal_mul,
      hQx,hRx,← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at heq
    have he₁ : re (inner 𝕜 (R x) (P (Q x))) = re (inner 𝕜 (Q x) (P (R x))) := by
      have h := hsP (R x) (Q x)
      change inner 𝕜 (P (R x)) (Q x) = inner 𝕜 (R x) (P (Q x)) at h
      rw [← h,inner_re_symm]
    have he₂ : re (inner 𝕜 ((1-(r:𝕜) • Q) x) (P (R x))) =
        re (inner 𝕜 x (P (R x))) - r * re (inner 𝕜 (Q x) (P (R x))) := by
      change re (inner 𝕜 (x - (r:𝕜) • Q x) (P (R x))) = _
      rw [inner_sub_left,inner_smul_left,map_sub,RCLike.conj_ofReal,RCLike.re_ofReal_mul]
    have h₁x := h₁ x
    have h₂x := h₂ x
    rw [he₁] at h₁x
    rw [he₂] at h₂x
    change 0 ≤ re (inner 𝕜 ((P*R+R*P+(C:𝕜) • Q) x) x)
    rw [inner_re_symm]
    change 0 ≤ re (inner 𝕜 x (P (R x)+R (P x)+(C:𝕜) • Q x))
    have hrx : inner 𝕜 x (R (P x)) = inner 𝕜 (R x) (P x) := (hsR x (P x)).symm
    have hpx : inner 𝕜 x (P (R x)) = inner 𝕜 (P x) (R x) := (hsP x (R x)).symm
    rw [inner_add_right,inner_add_right,inner_smul_right,map_add,map_add,
      RCLike.re_ofReal_mul,hrx,hpx,inner_re_symm (R x) (P x)]
    have h₁r := mul_le_mul_of_nonneg_left h₁x hr
    rw [hpx] at h₂x
    have heqC := congrArg (fun z : ℝ => C*z) heq
    nlinarith only [h₁r,h₂x,heqC]

theorem cutoff_inner_right (A : ℝ → Op) (hA : Continuous A) (b : ℝ) (x y : H) :
    inner 𝕜 x (cutoff A b y) =
      ((2/Real.pi : ℝ) : 𝕜) * ∫ t in 0..b, inner 𝕜 x (A t y) := by
  let E := ContinuousLinearMap.apply 𝕜 H y
  let L := (innerSL 𝕜 x).comp E
  have hi := hA.intervalIntegrable (μ := volume) 0 b
  rw [cutoff]
  change L (((2/Real.pi:ℝ):𝕜) • ∫ t in 0..b, A t) = _
  rw [map_smul,← L.intervalIntegral_comp_comm hi,smul_eq_mul]
  rfl

theorem cutoff_positive (A : ℝ → Op) (hA : Continuous A) (hP : ∀ t, (A t).IsPositive)
    {b : ℝ} (hb : 0 ≤ b) : (cutoff A b).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  constructor
  · intro x y
    change inner 𝕜 (cutoff A b x) y = inner 𝕜 x (cutoff A b y)
    rw [← inner_conj_symm (𝕜 := 𝕜) (cutoff A b x) y,cutoff_inner_right A hA,cutoff_inner_right A hA,
      map_mul,RCLike.conj_ofReal]
    congr 1
    calc (starRingEnd 𝕜) (∫ t in 0..b, inner 𝕜 y (A t x)) =
        ∫ t in 0..b, (starRingEnd 𝕜) (inner 𝕜 y (A t x)) :=
          (intervalIntegral.intervalIntegral_conj (f := fun t => inner 𝕜 y (A t x)) (a := 0) (b := b) (μ := volume)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        change (starRingEnd 𝕜) (inner 𝕜 y (A t x)) = inner 𝕜 x (A t y)
        rw [inner_conj_symm,(hP t).inner_left_eq_inner_right]
  · intro x
    change 0 ≤ re (inner 𝕜 (cutoff A b x) x)
    rw [inner_re_symm,cutoff_inner_right A hA,RCLike.re_ofReal_mul]
    have hi : IntervalIntegrable (fun t => inner 𝕜 x (A t x)) volume 0 b :=
      (continuous_const.inner ((ContinuousLinearMap.apply 𝕜 H x).continuous.comp hA)).intervalIntegrable _ _
    have hn : 0 ≤ ∫ t in 0..b, re (inner 𝕜 x (A t x)) :=
      intervalIntegral.integral_nonneg hb fun t _ => (hP t).re_inner_nonneg_right x
    have he := intervalIntegral.intervalIntegral_re hi
    rw [he] at hn
    exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hn

theorem cutoff_anti (P : Op) (Q R : ℝ → Op) (C : ℝ)
    (hQ : Continuous Q) (hR : Continuous R) (b : ℝ) :
    cutoff (fun t => P*R t+R t*P+(C:𝕜) • Q t) b =
    P*cutoff R b+cutoff R b*P+(C:𝕜) • cutoff Q b := by
  let A : Op →L[𝕜] Op := ContinuousLinearMap.mul 𝕜 Op P
  let B : Op →L[𝕜] Op := (ContinuousLinearMap.mul 𝕜 Op).flip P
  let D : Op →L[𝕜] Op := ((C:𝕜) • 1)
  have ha := (A.continuous.comp hR).intervalIntegrable (μ := volume) 0 b
  have hb := (B.continuous.comp hR).intervalIntegrable (μ := volume) 0 b
  have hd := (D.continuous.comp hQ).intervalIntegrable (μ := volume) 0 b
  change cutoff (fun t => A (R t)+B (R t)+D (Q t)) b =
    A (cutoff R b)+B (cutoff R b)+D (cutoff Q b)
  unfold cutoff
  rw [map_smul,map_smul,map_smul,← smul_add,← smul_add]
  congr 1
  change (∫ t in 0..b, ((A ∘ R) t + (B ∘ R) t) + (D ∘ Q) t) = _
  rw [intervalIntegral.integral_add (ha.add hb) hd,intervalIntegral.integral_add ha hb]
  simp only [Function.comp_apply]
  rw [A.intervalIntegral_comp_comm (hR.intervalIntegrable _ _),
    B.intervalIntegral_comp_comm (hR.intervalIntegrable _ _),
    D.intervalIntegral_comp_comm (hQ.intervalIntegrable _ _)]

omit [CompleteSpace H] in
theorem positive_strong_limit (A : ℝ → Op) (F : Op)
    (hA : ∀ᶠ t in atTop, (A t).IsPositive)
    (hF : ∀ x, Tendsto (fun t : ℝ => A t x) atTop (𝓝 (F x))) :
    F.IsPositive := by
  constructor
  · intro x y
    have hc₁ : Continuous (fun z : H => inner 𝕜 z y) := continuous_id.inner continuous_const
    have hc₂ : Continuous (fun z : H => inner 𝕜 x z) := continuous_const.inner continuous_id
    have h₁ := (hc₁.tendsto (F x)).comp (hF x)
    have h₂ := (hc₂.tendsto (F y)).comp (hF y)
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (hA.mono fun t ht => ht.inner_left_eq_inner_right x y)
  · intro x
    change 0 ≤ re (inner 𝕜 (F x) x)
    have hc : Continuous (fun z : H => inner 𝕜 z x) := continuous_id.inner continuous_const
    have hh := (RCLike.continuous_re.tendsto _).comp ((hc.tendsto (F x)).comp (hF x))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hh (hA.mono fun t ht => ht.re_inner_nonneg_left x)

theorem bounded_transform_positive (P : Op) (Q R : ℝ → Op) (F : Op) (C : ℝ)
    (hQ : Continuous Q) (hR : Continuous R) (hiQ : Integrable Q)
    (hF : ∀ x, Tendsto (fun b : ℝ => cutoff R b x) atTop (𝓝 (F x)))
    (hpos : ∀ t, (P*R t+R t*P+(C:𝕜) • Q t).IsPositive) :
    (P*F+F*P+(C:𝕜) • (((2/Real.pi:ℝ):𝕜) • ∫ t in Set.Ioi 0, Q t)).IsPositive := by
  let A : ℝ → Op := fun t => P*R t+R t*P+(C:𝕜) • Q t
  let K : Op := ((2/Real.pi:ℝ):𝕜) • ∫ t in Set.Ioi 0, Q t
  have hd : Continuous (fun t => (C : 𝕜) • Q t) := by
    let M : Op →L[𝕜] Op := (C:𝕜) • 1
    exact M.continuous.comp hQ
  have hc : Continuous A := ((continuous_const.mul hR).add (hR.mul continuous_const)).add hd
  have hq : Tendsto (cutoff Q) atTop (𝓝 K) :=
    tendsto_const_nhds.smul (intervalIntegral_tendsto_integral_Ioi 0 hiQ.integrableOn tendsto_id)
  apply positive_strong_limit (cutoff A)
  · exact (eventually_ge_atTop 0).mono fun b hb => cutoff_positive A hc hpos hb
  · intro x
    have hq' := ((ContinuousLinearMap.apply 𝕜 H x).continuous.tendsto K).comp hq
    have h₁ := (P.continuous.tendsto (F x)).comp (hF x)
    have h₂ := hF (P x)
    have h₃ : Tendsto (fun b : ℝ => (C:𝕜) • cutoff Q b x) atTop (𝓝 ((C:𝕜) • K x)) :=
      tendsto_const_nhds.smul hq'
    simpa only [A,K,cutoff_anti P Q R C hQ hR,Function.comp_def,add_apply,smul_apply,
      mul_apply_eq_comp,comp_apply] using (h₁.add h₂).add h₃

end Bost.KK.BottResolvent

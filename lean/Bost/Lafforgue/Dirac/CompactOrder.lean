module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

open scoped InnerProductSpace
open Metric

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem isCompactOperator_mul_left (A : E →L[ℂ] E) {B : E →L[ℂ] E} (hB : IsCompactOperator B) :
    IsCompactOperator (A * B) :=
  hB.clm_comp A

omit [CompleteSpace E] in
theorem isCompactOperator_mul_right {A : E →L[ℂ] E} (hA : IsCompactOperator A) (B : E →L[ℂ] E) :
    IsCompactOperator (A * B) :=
  hA.comp_clm B

theorem isCompactOperator_of_norm_sq_le {S K : E →L[ℂ] E} (hK : IsCompactOperator K)
    (h : ∀ x, ‖S x‖ ^ 2 ≤ ‖K x‖ * ‖x‖) : IsCompactOperator S := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball (S : E →ₗ[ℂ] E) one_pos).2 ?_
  have hKt : TotallyBounded ((K : E →ₗ[ℂ] E) '' ball 0 1) :=
    ((isCompactOperator_iff_isCompact_closure_image_ball (K : E →ₗ[ℂ] E) one_pos).1
      hK).totallyBounded.subset subset_closure
  simp only [ContinuousLinearMap.coe_coe] at hKt ⊢
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hKt (ε ^ 2 / 2)
    (by positivity)
  have hpre : ∀ y ∈ t, ∃ x ∈ ball (0 : E) 1, K x = y := fun y hy => hts hy
  choose! g hgB hgK using hpre
  refine ⟨(fun y => S (g y)) '' t, htf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨S (g y), ⟨y, hy, rfl⟩, ?_⟩
  rw [mem_ball, dist_eq_norm, ← map_sub]
  have h1 : ‖K (x - g y)‖ < ε ^ 2 / 2 := by
    rw [map_sub, hgK y hy, ← dist_eq_norm]; exact hxy
  have h2 : ‖x - g y‖ < 2 := by
    calc ‖x - g y‖ ≤ ‖x‖ + ‖g y‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 (hgB y hy))
      _ = 2 := by norm_num
  have h4 : ‖S (x - g y)‖ ^ 2 < ε ^ 2 := by
    calc ‖S (x - g y)‖ ^ 2 ≤ ‖K (x - g y)‖ * ‖x - g y‖ := h _
      _ < (ε ^ 2 / 2) * 2 := by
          rcases eq_or_lt_of_le (norm_nonneg (x - g y)) with h0 | h0
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul h1 h2.le h0 (by positivity)
      _ = ε ^ 2 := by ring
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h4

theorem isCompactOperator_of_nonneg_le {T K : E →L[ℂ] E} (hT : 0 ≤ T) (hTK : T ≤ K)
    (hK : IsCompactOperator K) : IsCompactOperator T := by
  set S := CFC.sqrt T
  have hS : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT
  have hsym : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := fun x y => hS.isSymmetric x y
  have hSc : IsCompactOperator S := by
    refine isCompactOperator_of_norm_sq_le hK fun x => ?_
    have e1 : ‖S x‖ ^ 2 = RCLike.re ⟪T x, x⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hsym, ← hSS]
      rfl
    have e2 : RCLike.re ⟪T x, x⟫_ℂ ≤ RCLike.re ⟪K x, x⟫_ℂ := by
      have := (ContinuousLinearMap.le_def.1 hTK).re_inner_nonneg_left x
      rw [sub_apply, inner_sub_left, map_sub] at this
      linarith
    have e3 : RCLike.re ⟪K x, x⟫_ℂ ≤ ‖K x‖ * ‖x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    linarith
  rw [← hSS]
  exact isCompactOperator_mul_right hSc S

theorem isCompactOperator_cfc_of_le {R K : E →L[ℂ] E} (hR : IsSelfAdjoint R) {a b : ℝ}
    (hab : a < b) (hRK : R ≤ algebraMap ℝ (E →L[ℂ] E) a + K) (hK : IsCompactOperator K)
    {h : ℝ → ℝ} (hc : Continuous h) (hz : ∀ r ≤ b, h r = 0) :
    IsCompactOperator (cfc h R : E →L[ℂ] E) := by
  set f : ℝ → ℝ := fun r => max (r - a) 0 with hf
  have fc : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  set q : ℝ → ℝ := fun r => Real.sqrt (f r) with hq
  have qc : Continuous q := fc.sqrt
  set Q := cfc q R
  have hQ : IsSelfAdjoint Q := cfc_predicate q R
  have hRa : cfc (fun r => r - a) R = R - algebraMap ℝ (E →L[ℂ] E) a := by
    rw [cfc_sub (fun r => r) (fun _ => a) R, cfc_id' ℝ R hR, cfc_const a R hR]
  have hP : cfc (fun r => f r * f r) R = Q * (R - algebraMap ℝ (E →L[ℂ] E) a) * Q := by
    rw [← hRa, ← cfc_mul q (fun r => r - a) R, ← cfc_mul _ q R]
    refine cfc_congr fun r _ => ?_
    simp only [hq]
    have hfr : 0 ≤ f r := le_max_right _ _
    have e1 : Real.sqrt (f r) * (r - a) * Real.sqrt (f r) = (r - a) * f r := by
      rw [mul_comm (Real.sqrt (f r)) (r - a), mul_assoc, Real.mul_self_sqrt hfr]
    rw [e1]
    rcases le_total a r with har | har
    · have : f r = r - a := max_eq_left (by linarith)
      rw [this]
    · have : f r = 0 := max_eq_right (by linarith)
      rw [this, mul_zero, mul_zero]
  have hP0 : 0 ≤ cfc (fun r => f r * f r) R := cfc_nonneg fun r _ => mul_self_nonneg _
  have hPK : cfc (fun r => f r * f r) R ≤ Q * K * Q := by
    rw [hP]
    refine hQ.conjugate_le_conjugate ?_
    rw [sub_le_iff_le_add']
    exact hRK
  have hPc : IsCompactOperator (cfc (fun r => f r * f r) R : E →L[ℂ] E) :=
    isCompactOperator_of_nonneg_le hP0 hPK
      (isCompactOperator_mul_right (isCompactOperator_mul_left Q hK) Q)
  set g : ℝ → ℝ := fun r => h r / (max (r - a) (b - a)) ^ 2 with hg
  have hden : ∀ r, 0 < (max (r - a) (b - a)) ^ 2 := fun r =>
    pow_pos (lt_of_lt_of_le (by linarith) (le_max_right _ _)) 2
  have gc : Continuous g :=
    hc.div (((continuous_id.sub continuous_const).max continuous_const).pow 2)
      fun r => (hden r).ne'
  have hhg : cfc h R = cfc (fun r => g r * (f r * f r)) R := by
    refine cfc_congr fun r _ => ?_
    simp only [hg, hf]
    rcases le_or_gt r b with hrb | hrb
    · rw [hz r hrb, zero_div, zero_mul]
    · have e1 : max (r - a) (b - a) = r - a := max_eq_left (by linarith)
      have e2 : max (r - a) 0 = r - a := max_eq_left (by linarith)
      have e3 : r - a ≠ 0 := by linarith
      rw [e1, e2]
      field_simp
  rw [hhg, cfc_mul g (fun r => f r * f r) R]
  exact isCompactOperator_mul_left _ hPc

end Bost.Lafforgue.Dirac

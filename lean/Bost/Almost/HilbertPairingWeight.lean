module

public import Bost.Almost.WeightedHilbertPair
public import Bost.Almost.DiracHodgePairWeight

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped InnerProductSpace unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem weightedHilbertPairing_norm (P : E →L[ℂ] E) : ‖weightedHilbertPairing P‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro y
  rw [weightedHilbertPairing_apply]
  calc
    _ ≤ ‖Conj.ofConj x‖*‖P y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖P‖*‖y‖) := mul_le_mul_of_nonneg_left (P.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace E] in
theorem weightedHilbertPairing_continuous : Continuous (weightedHilbertPairing : (E →L[ℂ] E) → Conj E →L[ℂ] E →L[ℂ] ℂ) := by
  have hL : LipschitzWith 1 (weightedHilbertPairing (E:=E)) := by
    apply LipschitzWith.of_dist_le_mul
    intro P Q
    rw [dist_eq_norm,dist_eq_norm]
    have h : weightedHilbertPairing P-weightedHilbertPairing Q=weightedHilbertPairing (P-Q) := by
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      simp only [sub_apply,weightedHilbertPairing_apply,inner_sub_right]
    rw [h,NNReal.coe_one,one_mul]
    exact weightedHilbertPairing_norm (P-Q)
  exact hL.continuous

variable (PL PR : E →L[ℂ] E)

def hilbertPairWeightBound : ℝ := (‖PL‖+1)*(‖PR‖+1)

omit [CompleteSpace E] in
theorem hilbertPairWeightBound_pos : 0 < hilbertPairWeightBound PL PR := by unfold hilbertPairWeightBound; positivity

def hilbertPairWeight (t : I) : E →L[ℂ] E := (hilbertPairWeightBound PL PR)⁻¹ • (graphWeightInterp PL t*graphWeightInterp PR t)

omit [CompleteSpace E] in
theorem graphWeightInterp_norm_bound (Q : E →L[ℂ] E) (t : I) : ‖graphWeightInterp Q t‖ ≤ ‖Q‖+1 := by
  unfold graphWeightInterp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2),abs_of_nonneg t.property.1]
  calc
    _ ≤ 1*‖Q‖+1*‖(1:E →L[ℂ] E)‖ := add_le_add (mul_le_mul_of_nonneg_right (by linarith [t.property.1]) (norm_nonneg _)) (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))
    _ ≤ _ := by
      have h : ‖(1:E →L[ℂ] E)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x
        rw [_root_.one_apply_eq_self,one_mul]
      rw [one_mul,one_mul]
      exact add_le_add_right h _

theorem hilbertPairWeight_norm (t : I) : ‖hilbertPairWeight PL PR t‖ ≤ 1 := by
  have h := hilbertPairWeightBound_pos PL PR
  rw [hilbertPairWeight,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h.le)]
  calc
    _ ≤ (hilbertPairWeightBound PL PR)⁻¹ * hilbertPairWeightBound PL PR := mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (graphWeightInterp_norm_bound PL t) (graphWeightInterp_norm_bound PR t) (norm_nonneg _) (by positivity))) (inv_nonneg.mpr h.le)
    _ = _ := inv_mul_cancel₀ h.ne'

theorem hilbertPairWeight_continuous : Continuous (hilbertPairWeight PL PR) :=
  (continuous_const (y := (hilbertPairWeightBound PL PR)⁻¹)).smul ((graphWeightInterp_continuous PL).mul (graphWeightInterp_continuous PR))

theorem hilbertPairWeight_nonneg (hL : 0 ≤ PL) (hR : 0 ≤ PR) (hC : Commute PL PR) (t : I) : 0 ≤ hilbertPairWeight PL PR t := by
  have hCL : Commute (graphWeightInterp PL t) (graphWeightInterp PR t) := by
    rw [graphWeightInterp_cfc PL hL,graphWeightInterp_cfc PR hR]
    exact (hC.cfc_real _).symm.cfc_real _ |>.symm
  have hM := hCL.mul_nonneg (graphWeightInterp_nonneg hL t) (graphWeightInterp_nonneg hR t)
  unfold hilbertPairWeight
  exact smul_nonneg (inv_nonneg.mpr (hilbertPairWeightBound_pos PL PR).le) hM

theorem hilbertPairWeight_injective (hL : 0 ≤ PL) (hR : 0 ≤ PR) (hLI : Function.Injective PL) (hRI : Function.Injective PR) (t : I) : Function.Injective (hilbertPairWeight PL PR t) := by
  intro x y h
  change (hilbertPairWeightBound PL PR)⁻¹ • (graphWeightInterp PL t (graphWeightInterp PR t x)) = (hilbertPairWeightBound PL PR)⁻¹ • (graphWeightInterp PL t (graphWeightInterp PR t y)) at h
  exact graphWeightInterp_injective PR hR hRI t (graphWeightInterp_injective PL hL hLI t ((smul_right_injective E (inv_ne_zero (hilbertPairWeightBound_pos PL PR).ne')) h))

end Bost.Lafforgue.Dirac

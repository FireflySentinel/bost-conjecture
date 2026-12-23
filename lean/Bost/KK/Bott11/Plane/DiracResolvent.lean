module

public import Bost.KK.Bott11.Plane.Operator
public import Bost.KK.Bott11.Plane.SchwartzCore

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem front_back (v : H) : front ℝ (back ℝ v) = (2⁻¹ : ℝ) • (v + conjOp v) := by
  apply Lp.ext
  filter_upwards [front_ae ℝ (back ℝ v), back_ae ℝ v, conjOp_ae v,
    Lp.coeFn_smul (2⁻¹ : ℝ) (v + conjOp v), Lp.coeFn_add v (conjOp v)] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₄, Pi.smul_apply, h₅, Pi.add_apply, h₃]
  refine Complex.ext ?_ ?_
  · simp [frontScalar, backScalar]
    ring
  · simp [frontScalar, backScalar]

theorem realLift_back (T : H →L[ℂ] H) (hT : preservesReal T) (v : H) :
    realLift ℝ T hT (back ℝ v) = back ℝ (T v) := by
  apply front_injective ℝ
  rw [realLift_front, front_back, front_back, T.map_smul_of_tower, map_add, ← hT]

theorem front_opNorm_le (A B : EucL2 ℝ →L[ℝ] EucL2 ℝ) (C D : H →L[ℂ] H)
    (h : ∀ x, front ℝ (A x - B x) = (C - D) (front ℝ x)) : ‖A - B‖ ≤ ‖C - D‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [sub_apply, ← front_norm ℝ (A x - B x), h, ← front_norm ℝ x]
  exact (C - D).le_opNorm _

theorem multiplier_commute (f g : Euc →ᵇ ℂ) : multiplier f * multiplier g = multiplier g * multiplier f := by
  rw [← multiplier_mul, ← multiplier_mul, mul_comm]

theorem denom_lam (t : ℝ) (x : Euc) : denom (lam t) x = 1 + t ^ 2 + ‖freq x‖ ^ 2 := by
  rw [denom, lam_sq]

theorem denom_one (x : Euc) : denom 1 x = 1 + ‖freq x‖ ^ 2 := by rw [denom, one_pow]

theorem qOp_resolvent (t : ℝ) :
    qOp 1 zero_lt_one * (1 - ((t ^ 2 : ℝ) : ℂ) • qOp (lam t) (lam_pos t)) =
      qOp (lam t) (lam_pos t) := by
  change multiplierHom (qSymbol 1 zero_lt_one) *
      (1 - ((t ^ 2 : ℝ) : ℂ) • multiplierHom (qSymbol (lam t) (lam_pos t))) =
    multiplierHom (qSymbol (lam t) (lam_pos t))
  rw [← map_one multiplierHom, ← map_smul, ← map_sub, ← map_mul]
  congr 1
  ext x
  change qVal 1 x * (1 - ((t ^ 2 : ℝ) : ℂ) * qVal (lam t) x) = qVal (lam t) x
  have h1 : ((1 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖freq x‖ ^ 2).ne'
  have h2 : ((1 + t ^ 2 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2 + ‖freq x‖ ^ 2).ne'
  rw [qVal, qVal, denom_one, denom_lam]
  simp only [one_div, Complex.ofReal_inv]
  field_simp
  push_cast
  ring

theorem rOp_resolvent (t : ℝ) (j : Fin 2) :
    rOp 1 zero_lt_one j * (1 - ((t ^ 2 : ℝ) : ℂ) • qOp (lam t) (lam_pos t)) =
      rOp (lam t) (lam_pos t) j := by
  change multiplierHom (rSymbol 1 zero_lt_one j) *
      (1 - ((t ^ 2 : ℝ) : ℂ) • multiplierHom (qSymbol (lam t) (lam_pos t))) =
    multiplierHom (rSymbol (lam t) (lam_pos t) j)
  rw [← map_one multiplierHom, ← map_smul, ← map_sub, ← map_mul]
  congr 1
  ext x
  change rVal 1 j x * (1 - ((t ^ 2 : ℝ) : ℂ) * qVal (lam t) x) = rVal (lam t) j x
  have h1 : ((1 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖freq x‖ ^ 2).ne'
  have h2 : ((1 + t ^ 2 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2 + ‖freq x‖ ^ 2).ne'
  rw [rVal, rVal, qVal, denom_one, denom_lam]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_div]
  field_simp
  push_cast
  ring

theorem rOp_square_sum :
    -(rOp 1 zero_lt_one 0 * rOp 1 zero_lt_one 0) - rOp 1 zero_lt_one 1 * rOp 1 zero_lt_one 1 =
      qOp 1 zero_lt_one - qOp 1 zero_lt_one * qOp 1 zero_lt_one := by
  change -(multiplierHom (rSymbol 1 zero_lt_one 0) * multiplierHom (rSymbol 1 zero_lt_one 0)) -
      multiplierHom (rSymbol 1 zero_lt_one 1) * multiplierHom (rSymbol 1 zero_lt_one 1) =
    multiplierHom (qSymbol 1 zero_lt_one) -
      multiplierHom (qSymbol 1 zero_lt_one) * multiplierHom (qSymbol 1 zero_lt_one)
  rw [← map_mul, ← map_mul, ← map_mul, ← map_neg, ← map_sub, ← map_sub]
  congr 1
  ext x
  change -(rVal 1 0 x * rVal 1 0 x) - rVal 1 1 x * rVal 1 1 x = qVal 1 x - qVal 1 x * qVal 1 x
  have h1 : ((1 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖freq x‖ ^ 2).ne'
  have hs : ((‖freq x‖ ^ 2 : ℝ) : ℂ) = (freq x 0 : ℂ) ^ 2 + (freq x 1 : ℂ) ^ 2 := by
    rw [← freq_sum_sq, Fin.sum_univ_two]
    push_cast
    rfl
  have e (j : Fin 2) : rVal 1 j x * rVal 1 j x =
      -((freq x j : ℂ) ^ 2) / ((1 + ‖freq x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [rVal, denom_one, Complex.ofReal_div, mul_mul_mul_comm, Complex.I_mul_I]
    ring
  have hq : qVal 1 x = (((1 + ‖freq x‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [qVal, denom_one, one_div, Complex.ofReal_inv]
  rw [e, e, hq]
  field_simp
  rw [Complex.ofReal_add, hs, Complex.ofReal_one]
  ring

theorem qCoord_commute (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    qCoord ℝ a ha * qCoord ℝ b hb = qCoord ℝ b hb * qCoord ℝ a ha := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (qCoord ℝ a ha (qCoord ℝ b hb x)) = front ℝ (qCoord ℝ b hb (qCoord ℝ a ha x))
  simp only [qCoord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) (multiplier_commute _ _)

theorem rCoord_qCoord_commute (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (j : Fin 2) :
    rCoord ℝ a ha j * qCoord ℝ b hb = qCoord ℝ b hb * rCoord ℝ a ha j := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (rCoord ℝ a ha j (qCoord ℝ b hb x)) = front ℝ (qCoord ℝ b hb (rCoord ℝ a ha j x))
  simp only [qCoord_front, rCoord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) (multiplier_commute _ _)

theorem rCoord_commute (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i j : Fin 2) :
    rCoord ℝ a ha i * rCoord ℝ b hb j = rCoord ℝ b hb j * rCoord ℝ a ha i := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (rCoord ℝ a ha i (rCoord ℝ b hb j x)) =
    front ℝ (rCoord ℝ b hb j (rCoord ℝ a ha i x))
  simp only [rCoord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) (multiplier_commute _ _)

theorem mirrored_rSymbol_zero (a : ℝ) (ha : 0 < a) : mirrored ℂ (rSymbol a ha 0) = rSymbol a ha 0 := by
  ext x
  change rVal a 0 (mirror x) = rVal a 0 x
  rw [rVal, rVal, freq_mirror_zero, denom_mirror]

theorem mirrored_rSymbol_one (a : ℝ) (ha : 0 < a) :
    mirrored ℂ (rSymbol a ha 1) = (-1 : ℂ) • rSymbol a ha 1 := by
  ext x
  change rVal a 1 (mirror x) = (-1 : ℂ) * rVal a 1 x
  rw [rVal, rVal, freq_mirror_one, denom_mirror, neg_div, Complex.ofReal_neg, neg_mul, neg_one_mul]

theorem reflect_rCoord_zero (a : ℝ) (ha : 0 < a) (x : EucL2 ℝ) :
    reflect ℝ (rCoord ℝ a ha 0 x) = rCoord ℝ a ha 0 (reflect ℝ x) := by
  apply front_injective ℝ
  rw [front_reflect, rCoord_front, rCoord_front, front_reflect, rOp, reflect_multiplier,
    mirrored_rSymbol_zero]

theorem reflect_rCoord_one (a : ℝ) (ha : 0 < a) (x : EucL2 ℝ) :
    reflect ℝ (rCoord ℝ a ha 1 x) = -rCoord ℝ a ha 1 (reflect ℝ x) := by
  apply front_injective ℝ
  rw [front_reflect, rCoord_front, map_neg, rCoord_front, front_reflect, rOp, reflect_multiplier,
    mirrored_rSymbol_one, multiplier_smul]
  exact congrArg (fun T : H →L[ℂ] H => T (reflect ℂ (front ℝ x)))
    (neg_one_smul ℂ (multiplier (rSymbol a ha 1)))

theorem qCoord_resolvent (t : ℝ) :
    qCoord ℝ 1 zero_lt_one * (1 - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t)) =
      qCoord ℝ (lam t) (lam_pos t) := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (qCoord ℝ 1 zero_lt_one (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x)) =
    front ℝ (qCoord ℝ (lam t) (lam_pos t) x)
  rw [qCoord_front, map_sub, (front ℝ).map_smul, qCoord_front, ← Complex.coe_smul]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) (qOp_resolvent t)

theorem rCoord_resolvent (t : ℝ) (j : Fin 2) :
    rCoord ℝ 1 zero_lt_one j * (1 - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t)) =
      rCoord ℝ (lam t) (lam_pos t) j := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (rCoord ℝ 1 zero_lt_one j (x - (t ^ 2) • qCoord ℝ (lam t) (lam_pos t) x)) =
    front ℝ (rCoord ℝ (lam t) (lam_pos t) j x)
  rw [rCoord_front, map_sub, (front ℝ).map_smul, qCoord_front, rCoord_front, ← Complex.coe_smul]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) (rOp_resolvent t j)

theorem rCoord_square_sum :
    -(rCoord ℝ 1 zero_lt_one 0 * rCoord ℝ 1 zero_lt_one 0) -
        rCoord ℝ 1 zero_lt_one 1 * rCoord ℝ 1 zero_lt_one 1 =
      qCoord ℝ 1 zero_lt_one - qCoord ℝ 1 zero_lt_one * qCoord ℝ 1 zero_lt_one := by
  ext1 x
  apply front_injective ℝ
  change front ℝ (-(rCoord ℝ 1 zero_lt_one 0 (rCoord ℝ 1 zero_lt_one 0 x)) -
      rCoord ℝ 1 zero_lt_one 1 (rCoord ℝ 1 zero_lt_one 1 x)) =
    front ℝ (qCoord ℝ 1 zero_lt_one x - qCoord ℝ 1 zero_lt_one (qCoord ℝ 1 zero_lt_one x))
  simp only [map_sub, map_neg, rCoord_front, qCoord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front ℝ x)) rOp_square_sum

end Bost.KK.Bott11.Plane

module

public import Bost.KK.BottDirac.RealForm

@[expose] public section
noncomputable section
open scoped BoundedContinuousFunction InnerProductSpace
open ContinuousLinearMap

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

theorem rOp_star (a : ℝ) (ha : 0 < a) (j : Fin 8) : star (rOp a ha j) = -rOp a ha j := by
  change star (multiplierHom (rSymbol a ha j)) = -multiplierHom (rSymbol a ha j)
  rw [← map_star,← map_neg]
  congr 1
  ext x
  simp [rSymbol,boundedOf_apply,rVal]

theorem rOp_commute (a : ℝ) (ha : 0 < a) (i j : Fin 8) : Commute (rOp a ha i) (rOp a ha j) := by
  change multiplier (rSymbol a ha i)*multiplier (rSymbol a ha j) = multiplier (rSymbol a ha j)*multiplier (rSymbol a ha i)
  rw [← multiplier_mul,← multiplier_mul,mul_comm]

def squareSymbol (a : ℝ) (ha : 0 < a) : Euc →ᵇ ℂ := -∑ j, rSymbol a ha j * rSymbol a ha j

theorem squareSymbol_apply (a : ℝ) (ha : 0 < a) (x : Euc) : squareSymbol a ha x = ((‖freq x‖^2/denom a x^2 : ℝ):ℂ) := by
  change -(∑ j, rVal a j x*rVal a j x) = _
  rw [← freq_sum_sq,Finset.sum_div]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold rVal
  rw [show (↑(freq x j/denom a x):ℂ)*Complex.I*(↑(freq x j/denom a x)*Complex.I) = (↑(freq x j/denom a x):ℂ)^2*Complex.I^2 by ring,Complex.I_sq]
  push_cast
  ring

theorem squareSymbol_bound (a : ℝ) (ha : 0 < a) (x : Euc) : ‖squareSymbol a ha x‖ ≤ 1/a^2 := by
  rw [squareSymbol_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hd : 0 < denom a x := denom_pos ha x
  apply (div_le_div_iff₀ (pow_pos hd 2) (sq_pos_of_pos ha)).2
  unfold denom
  nlinarith [sq_nonneg (a^2),sq_nonneg (‖freq x‖^2),mul_nonneg (sq_nonneg a) (sq_nonneg ‖freq x‖)]

theorem rOp_square_bound (a : ℝ) (ha : 0 < a) : ‖-(∑ j, rOp a ha j*rOp a ha j)‖ ≤ 1/a^2 := by
  change ‖-(∑ j, multiplierHom (rSymbol a ha j)*multiplierHom (rSymbol a ha j))‖ ≤ _
  simp only [← map_mul,← map_sum,← map_neg]
  exact (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le (by positivity)).2 (squareSymbol_bound a ha))

theorem rOp_square_formula (a : ℝ) (ha : 0 < a) : -(∑ j,rOp a ha j*rOp a ha j) = qOp a ha - ((a^2:ℝ):ℂ) • (qOp a ha*qOp a ha) := by
  change -(∑ j,multiplierHom (rSymbol a ha j)*multiplierHom (rSymbol a ha j)) = multiplierHom (qSymbol a ha) - ((a^2:ℝ):ℂ) • (multiplierHom (qSymbol a ha)*multiplierHom (qSymbol a ha))
  simp only [← map_mul,← map_sum,← map_neg]
  rw [← map_smul,← map_sub]
  congr 1
  ext x
  change squareSymbol a ha x = qVal a x - ((a^2:ℝ):ℂ) * (qVal a x*qVal a x)
  rw [squareSymbol_apply]
  unfold qVal
  push_cast
  field_simp [show (denom a x:ℂ) ≠ 0 by exact_mod_cast (denom_pos ha x).ne']
  simp [denom]

variable (𝕜 : Type) [RCLike 𝕜]

theorem rCoord_commute (a : ℝ) (ha : 0 < a) (i j : Fin 8) : Commute (rCoord 𝕜 a ha i) (rCoord 𝕜 a ha j) := by
  ext1 x
  apply front_injective 𝕜
  change front 𝕜 (rCoord 𝕜 a ha i (rCoord 𝕜 a ha j x)) = front 𝕜 (rCoord 𝕜 a ha j (rCoord 𝕜 a ha i x))
  rw [rCoord_front,rCoord_front,rCoord_front,rCoord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front 𝕜 x)) (rOp_commute a ha i j).eq

theorem rCoord_star (a : ℝ) (ha : 0 < a) (j : Fin 8) : star (rCoord 𝕜 a ha j) = -rCoord 𝕜 a ha j := by
  symm
  rw [star_eq_adjoint,eq_adjoint_iff]
  intro x y
  apply (show Function.Injective (frontScalar 𝕜) from fun a b h => by have hh := congrArg (backScalar 𝕜) h; simpa only [backScalar_frontScalar] using hh)
  rw [← front_inner,← front_inner,neg_apply,map_neg,rCoord_front,rCoord_front,← neg_apply,← rOp_star,star_eq_adjoint,adjoint_inner_left]

theorem rCoord_square_bound (a : ℝ) (ha : 0 < a) : ‖-(∑ j, rCoord 𝕜 a ha j*rCoord 𝕜 a ha j)‖ ≤ 1/a^2 := by
  apply opNorm_le_bound _ (by positivity) fun x => ?_
  rw [← front_norm 𝕜 _,← front_norm 𝕜 x]
  have he : front 𝕜 ((-(∑ j,rCoord 𝕜 a ha j*rCoord 𝕜 a ha j)) x) = (-(∑ j,rOp a ha j*rOp a ha j)) (front 𝕜 x) := by
    simp only [neg_apply,sum_apply,map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change front 𝕜 (rCoord 𝕜 a ha j (rCoord 𝕜 a ha j x)) = _
    rw [rCoord_front,rCoord_front]
    rfl
  rw [he]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (rOp_square_bound a ha) (norm_nonneg _))

theorem rCoord_square_formula (a : ℝ) (ha : 0 < a) : -(∑ j,rCoord 𝕜 a ha j*rCoord 𝕜 a ha j) = qCoord 𝕜 a ha - ((a^2:ℝ):𝕜) • (qCoord 𝕜 a ha*qCoord 𝕜 a ha) := by
  ext1 x
  apply front_injective 𝕜
  have he : front 𝕜 ((-(∑ j,rCoord 𝕜 a ha j*rCoord 𝕜 a ha j)) x) = (-(∑ j,rOp a ha j*rOp a ha j)) (front 𝕜 x) := by
    simp only [neg_apply,sum_apply,map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change front 𝕜 (rCoord 𝕜 a ha j (rCoord 𝕜 a ha j x)) = _
    rw [rCoord_front,rCoord_front]
    rfl
  rw [he,rOp_square_formula]
  change qOp a ha (front 𝕜 x) - ((a^2:ℝ):ℂ) • qOp a ha (qOp a ha (front 𝕜 x)) = front 𝕜 (qCoord 𝕜 a ha x - ((a^2:ℝ):𝕜) • qCoord 𝕜 a ha (qCoord 𝕜 a ha x))
  rw [map_sub,front_smul,qCoord_front,qCoord_front,qCoord_front]
  simp [frontScalar,RCLike.map_apply]

end Bost.KK.BottDirac

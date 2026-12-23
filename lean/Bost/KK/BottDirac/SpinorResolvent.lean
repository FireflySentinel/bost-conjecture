module

public import Bost.KK.BottDirac.Spinor
public import Bost.KK.BottDirac.ResolventAlgebra

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Bost.KK.BottClifford

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

theorem tensorMat_one_norm (T : Op 𝕜) : ‖tensorMat 𝕜 1 T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [tensorMat_one_apply,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (T.le_opNorm _)

theorem Q_norm (a : ℝ) (ha : 0 < a) : ‖Q 𝕜 a ha‖ ≤ 1/a^2 :=
  (tensorMat_one_norm 𝕜 _).trans ((realLift_norm 𝕜 _ _).trans (qOp_norm a ha))

theorem R_star (a : ℝ) (ha : 0 < a) : star (R 𝕜 a ha) = R 𝕜 a ha := by
  change ContinuousLinearMap.adjoint (∑ j,tensorMat 𝕜 (D 𝕜 j) (rCoord 𝕜 a ha j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp [tensorMat_star,D_star,rCoord_star,tensorMat_neg_left,tensorMat_neg_right]

theorem R_square (a : ℝ) (ha : 0 < a) : R 𝕜 a ha * R 𝕜 a ha = tensorMat 𝕜 1 (-(∑ j,rCoord 𝕜 a ha j*rCoord 𝕜 a ha j)) := by
  let A (j : Fin 8) := tensorMat 𝕜 (D 𝕜 j) (rCoord 𝕜 a ha j)
  have hanti (i j : Fin 8) (h : i ≠ j) : A i * A j = -(A j * A i) := by
    simp [A,tensorMat_mul,D_anticomm 𝕜 h,(rCoord_commute 𝕜 a ha i j).eq,tensorMat_neg_left]
  have hs (i : Fin 8) : A i*A i = -tensorMat 𝕜 1 (rCoord 𝕜 a ha i*rCoord 𝕜 a ha i) := by
    simp [A,tensorMat_mul,D_square,tensorMat_neg_left]
  have hsum : R 𝕜 a ha * R 𝕜 a ha = ∑ i,A i*A i :=
    sum_square_of_anticommute 𝕜 A hanti
  rw [hsum]
  ext1 x
  apply PiLp.ext
  intro i
  simp [hs,tensorMat_one_apply]

theorem R_norm (a : ℝ) (ha : 0 < a) : ‖R 𝕜 a ha‖ ≤ 1/a := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [pow_two,← CStarRing.norm_star_mul_self,R_star,R_square]
  exact (tensorMat_one_norm 𝕜 _).trans (by simpa [div_pow] using rCoord_square_bound 𝕜 a ha)

theorem R_square_formula (a : ℝ) (ha : 0 < a) : R 𝕜 a ha * R 𝕜 a ha = Q 𝕜 a ha - ((a^2:ℝ):𝕜) • (Q 𝕜 a ha*Q 𝕜 a ha) := by
  rw [R_square,rCoord_square_formula,Q,tensorMat_mul,one_mul,tensorMat_sub_right]
  ext1 x
  apply PiLp.ext
  intro i
  simp [tensorMat_one_apply]

end Bost.KK.BottDirac

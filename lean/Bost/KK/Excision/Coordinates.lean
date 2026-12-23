module

public import Bost.KK.BottRadial

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty Matrix.Norms.L2Operator

namespace Bost.KK.Excision

open BottMatrix BottClifford Statement

def point (x : openCube 8) : Fin 8 → ℝ := (BottCube.homeo 8 x).ofLp

def first (x : openCube 8) : ℝ := point x 0

def tail (x : openCube 8) : Fin 8 → ℝ := Function.update (point x) 0 0

theorem continuous_point : Continuous point :=
  (PiLp.continuous_ofLp 2 fun _ : Fin 8 => ℝ).comp (BottCube.homeo 8).continuous

theorem continuous_first : Continuous first := (continuous_apply 0).comp continuous_point

theorem continuous_tail : Continuous tail := continuous_point.update 0 continuous_const

theorem tail_zero (x : openCube 8) : tail x 0 = 0 := Function.update_self _ _ _

theorem radius_split (x : openCube 8) : radiusSq (point x) = first x ^ 2 + radiusSq (tail x) := by
  unfold radiusSq first tail
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => Function.update (point x) 0 0 i ^ 2),
    Function.update_self, zero_pow two_ne_zero, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [Function.update_of_ne (Fin.succ_ne_zero i)])

theorem cubeDefect_eq (x : openCube 8) :
    BottRadial.cubeDefect x = (1 + radiusSq (point x))⁻¹ := by
  rw [point, BottRadial.radius_eq_norm_sq]
  rfl

theorem tendsto_cubeDefect : Tendsto (fun x => BottRadial.cubeDefect x)
    (cocompact (openCube 8)) (𝓝 0) :=
  ZeroAtInftyContinuousMapClass.zero_at_infty BottRadial.cubeDefect

theorem cliffLinear_smul (r : ℝ) (v : Fin 8 → ℝ) :
    cliffLinear ℂ (r • v) = (r : ℂ) • cliffLinear ℂ v := by
  have h : linear ℂ (r • v) = (r : ℂ) • linear ℂ v := by
    have hr : linearReal (r • v) = r • linearReal v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [linearReal, Bott.oct]
    ext i j
    simp [linear, hr]
  rw [cliffLinear, cliffLinear, h, star_smul, Complex.star_def, Complex.conj_ofReal]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases c <;> simp [Matrix.compRingEquiv_apply]

theorem cliffLinear_tail_anticomm (v : Fin 8 → ℝ) (h : v 0 = 0) :
    C ℂ 0 * cliffLinear ℂ v + cliffLinear ℂ v * C ℂ 0 = 0 := by
  have hs : ∑ i, coordinate 0 i * v i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · rw [hi, h, mul_zero]
    · rw [coordinate, Pi.single_eq_of_ne hi, zero_mul]
  rw [C, cliffLinear_anticomm, hs, mul_zero, RCLike.ofReal_zero, zero_smul]

theorem norm_C_le : ‖C ℂ (0 : Fin 8)‖ ≤ 1 := by
  have h : ‖C ℂ (0 : Fin 8)‖ * ‖C ℂ (0 : Fin 8)‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, C_star, C_square, CStarRing.norm_one]
  exact le_of_sq_le_sq (by rw [pow_two, h, one_pow]) zero_le_one

theorem norm_cliffLinear_sq (v : Fin 8 → ℝ) :
    ‖cliffLinear ℂ v‖ * ‖cliffLinear ℂ v‖ = radiusSq v := by
  rw [← CStarRing.norm_star_mul_self, cliffLinear_star, cliffLinear_square, norm_smul,
    CStarRing.norm_one, mul_one, RCLike.norm_ofReal, abs_of_nonneg (radiusSq_nonneg v)]

theorem continuous_cliffLinear : Continuous (cliffLinear ℂ) :=
  BottRadial.continuous_cliffLinear ℂ

end Bost.KK.Excision

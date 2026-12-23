module

public import Bost.KK.BottCube
public import Bost.KK.BottClifford

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.L2Operator ZeroAtInfty

namespace Bost.KK.BottRadial

open BottMatrix BottClifford Statement

abbrev Eu := EuclideanSpace ℝ (Fin 8)

variable (𝕜 : Type) [RCLike 𝕜]

theorem continuous_cliffLinear : Continuous (cliffLinear 𝕜) := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j
  · simpa [cliffLinear,Matrix.compRingEquiv_apply] using (continuous_const : Continuous (fun _ : Fin 8 → ℝ => (0:𝕜)))
  · simpa [cliffLinear,Matrix.compRingEquiv_apply,Matrix.star_apply,Function.comp_def] using
      (continuous_star.comp ((continuous_linear 𝕜).matrix_elem b a))
  · simpa [cliffLinear,Matrix.compRingEquiv_apply] using ((continuous_linear 𝕜).matrix_elem a b)
  · simpa [cliffLinear,Matrix.compRingEquiv_apply] using (continuous_const : Continuous (fun _ : Fin 8 → ℝ => (0:𝕜)))

def denom (x : Eu) : ℝ := Real.sqrt (1+‖x‖^2)

theorem denom_pos (x : Eu) : 0 < denom x := Real.sqrt_pos.mpr (by positivity)

theorem denom_continuous : Continuous denom :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

def bounded (x : Eu) : BottClifford.Mat 𝕜 := (((denom x)⁻¹ : ℝ) : 𝕜) • cliffLinear 𝕜 x

theorem radius_eq_norm_sq (x : Eu) : radiusSq x = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [radiusSq,Real.norm_eq_abs,sq_abs]

theorem bounded_star (x : Eu) : star (bounded 𝕜 x) = bounded 𝕜 x := by
  rw [bounded,star_smul,RCLike.star_def,RCLike.conj_ofReal,cliffLinear_star]

theorem bounded_square (x : Eu) : bounded 𝕜 x * bounded 𝕜 x =
    ((‖x‖^2 / (1+‖x‖^2):ℝ):𝕜) • 1 := by
  rw [bounded,smul_mul_smul_comm,cliffLinear_square,smul_smul,radius_eq_norm_sq,← RCLike.ofReal_mul,← RCLike.ofReal_mul]
  congr 2
  rw [← pow_two,inv_pow,denom,Real.sq_sqrt (by positivity),inv_mul_eq_div]

theorem bounded_norm_le (x : Eu) : ‖bounded 𝕜 x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_two,← CStarRing.norm_star_mul_self,bounded_star,bounded_square,norm_smul,RCLike.norm_ofReal,
    abs_of_nonneg (by positivity),norm_one,mul_one]
  simp only [one_pow]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem bounded_parity (x : Eu) :
    parity 𝕜 * bounded 𝕜 x = -(bounded 𝕜 x * parity 𝕜) := by
  rw [bounded,mul_smul_comm,smul_mul_assoc,parity_cliffLinear,smul_neg]

theorem bounded_continuous : Continuous (bounded 𝕜) := by
  have hc : Continuous (fun x : Eu => (((denom x)⁻¹:ℝ):𝕜)) :=
    RCLike.continuous_ofReal.comp (denom_continuous.inv₀ fun x => ne_of_gt (denom_pos x))
  exact hc.smul ((continuous_cliffLinear 𝕜).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous)

def defect : C₀(Eu,ℝ) where
  toFun x := (1+‖x‖^2)⁻¹
  continuous_toFun := (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun x : Eu => by
    change 1+‖x‖^2 ≠ 0; positivity)
  zero_at_infty' := by
    have h : Tendsto (fun x : Eu => ‖x‖^2) (cocompact Eu) atTop :=
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun x : Eu => le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)) h

def cubeBounded (x : openCube 8) : BottClifford.Mat 𝕜 := bounded 𝕜 (BottCube.homeo 8 x)

theorem cubeBounded_star (x : openCube 8) : star (cubeBounded 𝕜 x) = cubeBounded 𝕜 x :=
  bounded_star 𝕜 _

theorem cubeBounded_norm_le (x : openCube 8) : ‖cubeBounded 𝕜 x‖ ≤ 1 :=
  bounded_norm_le 𝕜 _

theorem cubeBounded_parity (x : openCube 8) :
    parity 𝕜 * cubeBounded 𝕜 x = -(cubeBounded 𝕜 x * parity 𝕜) :=
  bounded_parity 𝕜 _

theorem cubeBounded_continuous : Continuous (cubeBounded 𝕜) :=
  (bounded_continuous 𝕜).comp (BottCube.homeo 8).continuous

def cubeDefect : C₀(openCube 8,ℝ) := BottCube.pull (BottCube.homeo 8) defect

theorem cubeBounded_square (x : openCube 8) : cubeBounded 𝕜 x * cubeBounded 𝕜 x =
    ((1-cubeDefect x : ℝ):𝕜) • 1 := by
  rw [cubeBounded,bounded_square]
  congr 2
  change _ = 1-(1+‖BottCube.homeo 8 x‖^2)⁻¹
  field_simp
  ring

end Bost.KK.BottRadial

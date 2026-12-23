module

public import Bost.BottInst
public import Bost.KTheory.CubeCurrying
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

noncomputable section
open scoped unitInterval ZeroAtInfty Matrix.Norms.L2Operator

namespace Bost.KK.BottMatrix

open Statement
open LocallyCompact.CellBoundary

def radiusSq (x : Fin 8 → ℝ) : ℝ := ∑ i, x i ^ 2

theorem radiusSq_nonneg (x : Fin 8 → ℝ) : 0 ≤ radiusSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem continuous_radiusSq : Continuous radiusSq := by unfold radiusSq; fun_prop

def linearReal (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Bott.oct (x 0) (fun i => x i.succ)

theorem linearReal_mul_transpose (x : Fin 8 → ℝ) :
    linearReal x * (linearReal x).transpose = radiusSq x • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  rw [linearReal, Bott.oct_norm, radiusSq]
  congr 1

theorem oct_transpose (a : ℝ) (b : Fin 7 → ℝ) :
    (Bott.oct a b).transpose = Bott.oct a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bott.oct]

theorem transpose_linearReal_mul (x : Fin 8 → ℝ) :
    (linearReal x).transpose * linearReal x = radiusSq x • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := Bott.oct_norm (x 0) (-(fun i : Fin 7 => x i.succ))
  rw [← oct_transpose, Matrix.transpose_transpose, Finset.sum_congr rfl (fun i _ => neg_sq (x i.succ)),
    ← Fin.sum_univ_succ (fun i : Fin 8 => x i ^ 2)] at h
  exact h

theorem continuous_linearReal : Continuous linearReal := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [linearReal,Bott.oct] <;> fun_prop

variable (𝕜 : Type) [RCLike 𝕜]

def linear (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) 𝕜 :=
  (linearReal x).map (algebraMap ℝ 𝕜)

theorem continuous_linear : Continuous (linear 𝕜) := by
  apply continuous_matrix
  intro i j
  exact RCLike.continuous_ofReal.comp (continuous_linearReal.matrix_elem i j)

theorem star_linear (x : Fin 8 → ℝ) :
    star (linear 𝕜 x) = (linearReal x).transpose.map (algebraMap ℝ 𝕜) := by
  ext i j
  simp [linear, Matrix.star_apply, RCLike.star_def, RCLike.conj_ofReal]

theorem linear_mul_star (x : Fin 8 → ℝ) :
    linear 𝕜 x * star (linear 𝕜 x) = (radiusSq x : 𝕜) • (1 : Matrix (Fin 8) (Fin 8) 𝕜) := by
  rw [star_linear, linear, ← Matrix.map_mul, linearReal_mul_transpose]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem star_linear_mul (x : Fin 8 → ℝ) :
    star (linear 𝕜 x) * linear 𝕜 x = (radiusSq x : 𝕜) • (1 : Matrix (Fin 8) (Fin 8) 𝕜) := by
  rw [star_linear, linear, ← Matrix.map_mul, transpose_linearReal_mul]
  ext i j
  by_cases h : i = j <;> simp [h]

def scale (x : Fin 8 → ℝ) : ℝ := (max 1 (Real.sqrt (radiusSq x)))⁻¹

theorem continuous_scale : Continuous scale :=
  (continuous_const.max (Real.continuous_sqrt.comp continuous_radiusSq)).inv₀
    (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.sqrt (radiusSq x)))))

def bounded (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) 𝕜 :=
  (scale x : 𝕜) • linear 𝕜 x

theorem continuous_bounded : Continuous (bounded 𝕜) := by
  change Continuous (fun x => (scale x : 𝕜) • linear 𝕜 x)
  have hc : Continuous (fun x : Fin 8 → ℝ => (scale x : 𝕜)) := RCLike.continuous_ofReal.comp continuous_scale
  exact hc.smul (continuous_linear 𝕜)

def normSq (x : Fin 8 → ℝ) : ℝ := scale x ^ 2 * radiusSq x

theorem continuous_normSq : Continuous normSq := (continuous_scale.pow 2).mul continuous_radiusSq

theorem normSq_nonneg (x : Fin 8 → ℝ) : 0 ≤ normSq x := mul_nonneg (sq_nonneg _) (radiusSq_nonneg x)

theorem normSq_le_one (x : Fin 8 → ℝ) : normSq x ≤ 1 := by
  unfold normSq scale
  have h : 0 < max 1 (Real.sqrt (radiusSq x)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos h), one_mul]
  calc radiusSq x = (Real.sqrt (radiusSq x)) ^ 2 := (Real.sq_sqrt (radiusSq_nonneg x)).symm
       _ ≤ (max 1 (Real.sqrt (radiusSq x))) ^ 2 :=
         pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _

theorem normSq_eq_one (x : Fin 8 → ℝ) (h : 1 ≤ radiusSq x) : normSq x = 1 := by
  have hs : 1 ≤ Real.sqrt (radiusSq x) := by
    have he := Real.sq_sqrt (radiusSq_nonneg x)
    nlinarith [Real.sqrt_nonneg (radiusSq x)]
  rw [normSq,scale,max_eq_right hs,inv_pow,Real.sq_sqrt (radiusSq_nonneg x),inv_mul_cancel₀ (by linarith)]

theorem bounded_mul_star (x : Fin 8 → ℝ) :
    bounded 𝕜 x * star (bounded 𝕜 x) =
      (normSq x : 𝕜) • (1 : Matrix (Fin 8) (Fin 8) 𝕜) := by
  rw [bounded, star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_mul_smul_comm,
    linear_mul_star, smul_smul, normSq, RCLike.ofReal_mul, RCLike.ofReal_pow, pow_two]

theorem star_bounded_mul (x : Fin 8 → ℝ) :
    star (bounded 𝕜 x) * bounded 𝕜 x =
      (normSq x : 𝕜) • (1 : Matrix (Fin 8) (Fin 8) 𝕜) := by
  rw [bounded, star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_mul_smul_comm,
    star_linear_mul, smul_smul, normSq, RCLike.ofReal_mul, RCLike.ofReal_pow, pow_two]

def coords (t : Fin 8 → I) : Fin 8 → ℝ := fun i => 4 * (t i : ℝ) - 2

theorem continuous_coords : Continuous coords := by unfold coords; fun_prop

theorem radiusSq_coords_boundary (t : Fin 8 → I) (h : t ∉ openCube 8) : 1 ≤ radiusSq (coords t) := by
  have hb : ∃ i, t i = 0 ∨ t i = 1 := by
    change ¬ ¬ ∃ i, t i = 0 ∨ t i = 1 at h
    exact not_not.mp h
  obtain ⟨i, hi⟩ := hb
  have hle : (coords t i)^2 ≤ radiusSq (coords t) :=
    Finset.single_le_sum (fun j _ => sq_nonneg (coords t j)) (Finset.mem_univ i)
  rcases hi with hi|hi <;> simp [coords,hi] at hle <;> linarith

def defect : C(Fin 8 → I, ℝ) := ⟨fun t => 1 - normSq (coords t),
  continuous_const.sub (continuous_normSq.comp continuous_coords)⟩

theorem defect_zero_boundary (t : Fin 8 → I) (h : t ∉ openCube 8) : defect t = 0 := by
  change 1 - normSq (coords t) = 0
  rw [normSq_eq_one _ (radiusSq_coords_boundary t h),sub_self]

def compactDefect : C₀(openCube 8,ℝ) := restrictInterior defect defect_zero_boundary

theorem compactDefect_apply (t : openCube 8) : compactDefect t = 1 - normSq (coords t.val) := rfl

def spinor (x : Fin 8 → ℝ) : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜 :=
  Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜
    !![0,star (bounded 𝕜 x);bounded 𝕜 x,0]

def parity : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜 :=
  Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜 !![1,0;0,-1]

theorem spinor_star (x : Fin 8 → ℝ) : star (spinor 𝕜 x) = spinor 𝕜 x := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [spinor,Matrix.star_apply,Matrix.compRingEquiv_apply]

theorem parity_star : star (parity 𝕜) = parity 𝕜 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [parity,Matrix.star_apply,Matrix.compRingEquiv_apply,Matrix.one_apply,eq_comm]

theorem spinor_square (x : Fin 8 → ℝ) :
    spinor 𝕜 x * spinor 𝕜 x = (normSq x : 𝕜) • 1 := by
  rw [spinor, ← map_mul, Matrix.mul_fin_two]
  simp only [zero_mul,mul_zero,zero_add,add_zero,bounded_mul_star,star_bounded_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a = b <;> simp [Matrix.compRingEquiv_apply,h]
  all_goals rw [RCLike.real_smul_eq_coe_mul,mul_one]

theorem parity_square : parity 𝕜 * parity 𝕜 = 1 := by
  rw [parity, ← map_mul, ← map_one (Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜),Matrix.mul_fin_two]
  simp [Matrix.one_fin_two]

theorem parity_spinor (x : Fin 8 → ℝ) :
    parity 𝕜 * spinor 𝕜 x = -(spinor 𝕜 x * parity 𝕜) := by
  let e := Matrix.compRingEquiv (Fin 2) (Fin 8) 𝕜
  let P : Matrix (Fin 2) (Fin 2) (Matrix (Fin 8) (Fin 8) 𝕜) := !![1,0;0,-1]
  let F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 8) (Fin 8) 𝕜) := !![0,star (bounded 𝕜 x);bounded 𝕜 x,0]
  change e P * e F = -(e F * e P)
  rw [← e.map_mul,← e.map_mul,← e.map_neg]
  apply congrArg e
  simp [P,F]

theorem continuous_spinor : Continuous (spinor 𝕜) := by
  apply continuous_matrix
  intro i j
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  fin_cases i <;> fin_cases j <;> simp [spinor,Matrix.compRingEquiv_apply,Matrix.star_apply]
  all_goals first | exact continuous_const | exact (continuous_bounded 𝕜).matrix_elem _ _ |
    exact (continuous_star.comp ((continuous_bounded 𝕜).matrix_elem _ _))

end Bost.KK.BottMatrix

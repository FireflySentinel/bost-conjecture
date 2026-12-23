module

public import Bost.LieQuotient.Cartan.Bracket
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

@[expose] public section

open Matrix

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

noncomputable def kform (c : Br n) : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => LinearMap.trace ℝ (Vec n) ((c x).toLinearMap ∘ₗ (c y).toLinearMap))
    (fun x x' y => by simp [LinearMap.add_comp])
    (fun r x y => by simp [LinearMap.smul_comp])
    (fun x y y' => by simp [LinearMap.comp_add])
    (fun r x y => by simp [LinearMap.comp_smul])

theorem killingMat_eq_toMatrix₂' (c : Br n) :
    killingMat c = LinearMap.toMatrix₂' ℝ (kform c) := by
  ext i j
  simp [killingMat, kform]

theorem killingMat_apply (c : Br n) (i j : Fin n) :
    killingMat c i j = ∑ k, c (Pi.single i 1) (c (Pi.single j 1) (Pi.single k 1)) k := by
  rw [killingMat, Matrix.of_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', Matrix.trace]
  simp [LinearMap.toMatrix'_apply]

theorem continuous_killingMat : Continuous (killingMat : Br n → Matrix (Fin n) (Fin n) ℝ) := by
  have hev : ∀ x : Vec n, Continuous fun c : Br n => c x := fun x =>
    (ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] Vec n) x).continuous
  refine continuous_matrix fun i j => ?_
  simp_rw [killingMat_apply]
  exact continuous_finsetSum _ fun k _ =>
    (continuous_apply k).comp ((hev _).clm_apply ((hev _).clm_apply continuous_const))

theorem kform_rho (g : GL (Fin n) ℝ) (c : Br n) :
    kform (rho g c) = (kform c).compl₁₂ (Matrix.toLin' (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.toLin' (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)) := by
  have hinv : ∀ v : Vec n, (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [kform, LinearMap.mk₂_apply, LinearMap.compl₁₂_apply, Matrix.toLin'_apply]
  have key : (rho g c x).toLinearMap ∘ₗ (rho g c y).toLinearMap =
      Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ) ∘ₗ
        (((c ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)).toLinearMap ∘ₗ
          (c ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)).toLinearMap) ∘ₗ
            Matrix.toLin' (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, rho_apply, Matrix.toLin'_apply,
      hinv]
  rw [key, LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, hinv]

theorem killingMat_rho (g : GL (Fin n) ℝ) (c : Br n) :
    killingMat (rho g c) = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)ᵀ * killingMat c *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
  rw [killingMat_eq_toMatrix₂', kform_rho, LinearMap.toMatrix₂'_compl₁₂,
    LinearMap.toMatrix'_toLin', ← killingMat_eq_toMatrix₂']

theorem det_killingMat_rho (g : GL (Fin n) ℝ) (c : Br n) :
    (killingMat (rho g c)).det =
      (killingMat c).det * ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ).det) ^ 2 := by
  rw [killingMat_rho, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem det_inv_mul_det (g : GL (Fin n) ℝ) :
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ).det * (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

theorem abs_det_eq_one_iff (g : GL (Fin n) ℝ) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 ↔
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
  have h := det_inv_mul_det g
  have hsq : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ).det ^ 2 *
      (g : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
    rw [← mul_pow, h, one_pow]
  rw [← pow_eq_one_iff_of_nonneg (abs_nonneg (g : Matrix (Fin n) (Fin n) ℝ).det) two_ne_zero,
    sq_abs]
  constructor
  · intro hg
    rwa [hg, mul_one] at hsq
  · intro hg
    rwa [hg, one_mul] at hsq

theorem abs_det_eq_one_of_det_killingMat_eq {c : Br n} (hK : (killingMat c).det ≠ 0)
    {g : GL (Fin n) ℝ} (hg : (killingMat (rho g c)).det = (killingMat c).det) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  rw [det_killingMat_rho] at hg
  exact (abs_det_eq_one_iff g).mpr (mul_left_cancel₀ hK (hg.trans (mul_one _).symm))

theorem abs_det_eq_one_of_rho_eq {c : Br n} (hK : (killingMat c).det ≠ 0) {g : GL (Fin n) ℝ}
    (hg : rho g c = c) : |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 :=
  abs_det_eq_one_of_det_killingMat_eq hK (by rw [hg])

end Bost.LieQuotient.Cartan

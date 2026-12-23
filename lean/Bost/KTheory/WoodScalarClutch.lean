module

public import Bost.KTheory.Complexification
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix

namespace Bost.KTheory.WoodScalarClutch

def phase (z : I) : ℂ := Cplx.rot (Real.pi*z.val)

theorem continuous_phase : Continuous phase := by
  unfold phase Cplx.rot
  fun_prop

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase,Cplx.rot]
@[simp] theorem phase_one : phase 1 = -1 := by simp [phase,Cplx.rot,Complex.exp_pi_mul_I]

theorem phase_normsq (z : I) : phase z * star (phase z) = 1 := by
  apply Complex.ext
  · simp [phase,Cplx.rot_re,Cplx.rot_im,Complex.mul_re]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*z.val)]
  · simp [Complex.mul_im]; ring

def realC (t : I) : ℝ := Real.cos (Real.pi*t.val)
def realS (t : I) : ℝ := Real.sin (Real.pi*t.val)

theorem real_CS (t : I) : realC t ^ 2 + realS t ^ 2 = 1 := by
  unfold realC realS
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t.val)]

theorem continuous_realC : Continuous realC := by unfold realC; fun_prop
theorem continuous_realS : Continuous realS := by unfold realS; fun_prop

@[simp] theorem star_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

def cosPart (z t : I) : ℂ :=
  if t.val ≤ 1/2 then (realC t : ℂ)
  else -phase z * (realC t : ℂ)

theorem continuous_cosPart : Continuous fun p : I × I => cosPart p.1 p.2 := by
  unfold cosPart
  have hc : Continuous (fun p : I × I => (realC p.2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_realC.comp continuous_snd)
  apply Continuous.if_le hc ((continuous_phase.comp continuous_fst).neg.mul hc) (continuous_subtype_val.comp continuous_snd) continuous_const
  intro p hp
  change p.2.val = 1/2 at hp
  have h : realC p.2 = 0 := by unfold realC; rw [hp,show Real.pi*(1/2)=Real.pi/2 by ring,Real.cos_pi_div_two]
  simp [h]

theorem cosPart_mul_star (z t : I) : cosPart z t * star (cosPart z t) =
    (realC t^2 : ℝ) := by
  unfold cosPart
  split_ifs with h
  · rw [star_real, Complex.ofReal_pow, pow_two]
  · rw [star_mul]
    have hp := phase_normsq z
    rw [show (-phase z * (realC t : ℂ)) *
          (star (realC t : ℂ) * star (-phase z)) =
        (phase z * star (phase z)) * (realC t : ℂ)^2 by simp only [star_real,star_neg]; ring,
      hp, one_mul]
    rw [Complex.ofReal_pow]

def rotation (z t : I) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,0,0; 0,cosPart z t,-(realS t : ℂ);
    0,(realS t : ℂ), star (cosPart z t)]

theorem rotation_inv_right (z t : I) : rotation z t * (rotation z t)ᴴ = 1 := by
  have h : cosPart z t * star (cosPart z t) +
      (realS t : ℂ)^2 = 1 := by
    rw [cosPart_mul_star]
    exact_mod_cast real_CS t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,Matrix.mul_apply,Fin.sum_univ_three,Complex.conj_ofReal] <;>
    simp_all [pow_two,mul_comm,add_comm]

theorem rotation_inv_left (z t : I) : (rotation z t)ᴴ * rotation z t = 1 := by
  have h : cosPart z t * star (cosPart z t) + (realS t : ℂ)^2 = 1 := by
    rw [cosPart_mul_star]; exact_mod_cast real_CS t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,Matrix.mul_apply,Fin.sum_univ_three,Complex.conj_ofReal] <;>
    simp_all [pow_two,mul_comm,add_comm]

theorem continuous_rotation : Continuous fun p : I×I => rotation p.1 p.2 := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotation] <;>
    first | exact continuous_cosPart | exact continuous_cosPart.star | exact Complex.continuous_ofReal.comp (continuous_realS.comp continuous_snd) | exact (Complex.continuous_ofReal.comp (continuous_realS.comp continuous_snd)).neg | fun_prop

@[simp] theorem rotation_zero (z : I) : rotation z 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,cosPart,realC,realS, Matrix.one_apply]

theorem rotation_one (z : I) : rotation z 1 = diagonal ![1,phase z,star (phase z)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,cosPart,realC,realS, Matrix.diagonal_apply,Real.cos_pi,Real.sin_pi]

def initial : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1,1,0]

theorem initial_idem : initial*initial=initial := by
  rw [show initial = diagonal ![(1:ℂ),1,0] from rfl, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

def clutchP (z t : I) : Matrix (Fin 3) (Fin 3) ℂ := rotation z t * initial * (rotation z t)ᴴ

theorem clutchP_idem (z t : I) : clutchP z t * clutchP z t = clutchP z t := by
  calc
    _ = rotation z t * initial * ((rotation z t)ᴴ * rotation z t) * initial * (rotation z t)ᴴ := by simp only [clutchP,Matrix.mul_assoc]
    _ = _ := by rw [rotation_inv_left,Matrix.mul_one,Matrix.mul_assoc (rotation z t),initial_idem]; rfl

theorem continuous_clutchP : Continuous fun p : I×I => clutchP p.1 p.2 := by
  apply (continuous_rotation.mul continuous_const).mul
  apply continuous_matrix
  intro i j
  exact (continuous_rotation.matrix_elem j i).star

@[simp] theorem clutchP_zero (z : I) : clutchP z 0 = initial := by simp [clutchP]

@[simp] theorem clutchP_one (z : I) : clutchP z 1 = initial := by
  rw [clutchP,rotation_one]
  have h := phase_normsq z
  unfold initial
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp_all

theorem clutchP_entries (z t : I) : clutchP z t =
    !![1,0,0; 0,cosPart z t * star (cosPart z t), cosPart z t * (realS t : ℂ);
      0,(realS t : ℂ) * star (cosPart z t), (realS t : ℂ)^2] := by
  ext i j
  simp only [clutchP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [rotation,initial,pow_two]

def fold (t : I) : I := min t (unitInterval.symm t)

theorem continuous_fold : Continuous fold := continuous_id.min unitInterval.continuous_symm

@[simp] theorem fold_zero : fold 0 = 0 := by simp [fold]
@[simp] theorem fold_one : fold 1 = 0 := by simp [fold]

theorem realC_fold (t : I) : realC (fold t) = if t.val ≤ 1/2 then realC t else -realC t := by
  by_cases h : t.val ≤ 1/2
  · rw [ite_eq_left h]
    have hh : t ≤ unitInterval.symm t := by change t.val ≤ 1-t.val; linarith
    rw [fold,min_eq_left hh]
  · rw [ite_eq_right h]
    have hh : unitInterval.symm t ≤ t := by change 1-t.val ≤ t.val; linarith
    rw [fold,min_eq_right hh]
    change Real.cos (Real.pi*(1-t.val)) = -Real.cos (Real.pi*t.val)
    rw [show Real.pi*(1-t.val)=Real.pi-Real.pi*t.val by ring,Real.cos_pi_sub]

theorem realS_fold (t : I) : realS (fold t) = realS t := by
  by_cases h : t.val ≤ 1/2
  · have hh : t ≤ unitInterval.symm t := by change t.val ≤ 1-t.val; linarith
    rw [fold,min_eq_left hh]
  · have hh : unitInterval.symm t ≤ t := by change 1-t.val ≤ t.val; linarith
    rw [fold,min_eq_right hh]
    change Real.sin (Real.pi*(1-t.val)) = Real.sin (Real.pi*t.val)
    rw [show Real.pi*(1-t.val)=Real.pi-Real.pi*t.val by ring,Real.sin_pi_sub]

@[simp] theorem cosPart_phase_one (t : I) : cosPart 1 t = (realC t : ℂ) := by
  simp [cosPart]

@[simp] theorem cosPart_phase_zero (t : I) : cosPart 0 t = (realC (fold t) : ℂ) := by
  rw [realC_fold]
  unfold cosPart
  split_ifs <;> simp

end Bost.KTheory.WoodScalarClutch

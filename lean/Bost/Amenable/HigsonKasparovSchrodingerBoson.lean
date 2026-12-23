module

public import Bost.Amenable.HigsonKasparovSpinor
public import Bost.Amenable.HermiteLadder
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

variable {m : ℕ}

def unit (a : Fin m) : RealVec m := EuclideanSpace.single a 1

theorem sum_unit (w : RealVec m) : ∑ a,w a • unit a=w := by
  have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w
  simp only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] at h
  exact h

theorem inner_unit (a : Fin m) (x : RealVec m) : ⟪unit a,x⟫_ℝ=x a := by
  rw [unit,EuclideanSpace.inner_single_left,map_one,one_mul]

def ground (m : ℕ) : RealVec m → ℝ := hermD (0 : Fin m → ℕ)

theorem ground_eq (x : RealVec m) : ground m x=hermNorm 0^m*Real.exp (-(‖x‖^2/2)) := by
  have h (i : Fin m) : hermFun 0 (x i)=hermNorm 0*Real.exp (-((x i)^2/2)) := by
    rw [hermFun,herm_zero,Polynomial.eval_one,mul_one]
  rw [ground,hermD]
  simp only [Pi.zero_apply,h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,
    Finset.sum_neg_distrib,← Finset.sum_div,EuclideanSpace.real_norm_sq_eq]

theorem contDiff_hermD (α : Fin m → ℕ) : ContDiff ℝ ∞ (hermD α) := by
  change ContDiff ℝ ∞ fun x : RealVec m => ∏ i,hermFun (α i) (x i)
  refine contDiff_prod fun i _ => ?_
  have hf : ContDiff ℝ ∞ (hermFun (α i)) := by
    have hp : ContDiff ℝ ∞ fun t : ℝ => (herm (α i)).eval t := by
      simp only [Polynomial.eval_eq_sum_range]
      exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)
    exact (contDiff_const.mul hp).mul
      (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg)
  exact hf.comp (contDiff_piLp_apply 2)

def create (w : RealVec m) (g : RealVec m → ℝ) : RealVec m → ℝ :=
  fun x => (⟪w,x⟫_ℝ*g x-fderiv ℝ g x w)/Real.sqrt 2

def annihilate (w : RealVec m) (g : RealVec m → ℝ) : RealVec m → ℝ :=
  fun x => (⟪w,x⟫_ℝ*g x+fderiv ℝ g x w)/Real.sqrt 2

theorem contDiff_create (w : RealVec m) {g : RealVec m → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (create w g) := by
  have h₁ : ContDiff ℝ ∞ fun x : RealVec m => ⟪w,x⟫_ℝ := contDiff_const.inner ℝ contDiff_id
  have h₂ : ContDiff ℝ ∞ fun x => fderiv ℝ g x w :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((h₁.mul hg).sub h₂).div_const _

def bosonFn : ∀ {k : ℕ},(Fin k → RealVec m) → RealVec m → ℝ
  | 0,_ => ground m
  | _+1,u => create (u 0) (bosonFn (Fin.tail u))

theorem contDiff_bosonFn : ∀ {k : ℕ} (u : Fin k → RealVec m),ContDiff ℝ ∞ (bosonFn u)
  | 0,_ => contDiff_hermD _
  | _+1,u => contDiff_create _ (contDiff_bosonFn (Fin.tail u))

theorem differentiable_bosonFn {k : ℕ} (u : Fin k → RealVec m) : Differentiable ℝ (bosonFn u) :=
  (contDiff_bosonFn u).differentiable (by simp)

theorem bosonFn_cons {k : ℕ} (a : RealVec m) (u : Fin k → RealVec m) :
    bosonFn (Fin.cons a u)=create a (bosonFn u) := rfl

end Bost.Amenable.HigsonKasparov.Schrodinger

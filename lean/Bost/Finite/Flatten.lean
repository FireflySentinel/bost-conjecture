module

public import Bost.Finite.Transfer
public import Bost.Finite.Sample

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact

local notation "I" => Set.Icc (0:ℝ) 1

section Flatten

variable {B : Type*} [NormedRing B]
  {ι ι' ι'' κ κ' κ'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ] [Fintype κ']
  [Fintype κ'']

theorem rect_row_sum_le_norm {R : Type*} [SeminormedAddCommGroup R] (M : Matrix ι ι' R) (a : ι) :
    ∑ b, ‖M a b‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ a)
  have h' : ((∑ j, ‖M a j‖₊ : NNReal) : ℝ) ≤
      ((Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.mpr h
  simpa [NNReal.coe_sum] using h'

omit [Fintype ι] [Fintype ι''] in
theorem comp_mul (M : Matrix ι ι' (Matrix κ κ B)) (N : Matrix ι' ι'' (Matrix κ κ B)) :
    Matrix.comp ι ι'' κ κ B (M*N) = Matrix.comp ι ι' κ κ B M*Matrix.comp ι' ι'' κ κ B N := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem comp_sub (M N : Matrix ι ι' (Matrix κ κ' B)) :
    Matrix.comp ι ι' κ κ' B (M-N) = Matrix.comp ι ι' κ κ' B M-Matrix.comp ι ι' κ κ' B N := by
  ext ⟨i, a⟩ ⟨k, c⟩; rfl

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem comp_add (M N : Matrix ι ι' (Matrix κ κ' B)) :
    Matrix.comp ι ι' κ κ' B (M+N) = Matrix.comp ι ι' κ κ' B M+Matrix.comp ι ι' κ κ' B N := by
  ext ⟨i, a⟩ ⟨k, c⟩; rfl

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem comp_zero : Matrix.comp ι ι' κ κ' B 0 = 0 := by
  ext ⟨i, a⟩ ⟨k, c⟩; rfl

theorem norm_comp_le (M : Matrix ι ι' (Matrix κ κ' B)) : ‖Matrix.comp ι ι' κ κ' B M‖ ≤ ‖M‖ := by
  refine rect_norm_le (norm_nonneg _) fun ia => ?_
  obtain ⟨i, a⟩ := ia
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun j _ => rect_row_sum_le_norm (M i j) a) ?_
  exact rect_row_sum_le_norm M i

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem continuous_comp : Continuous (Matrix.comp ι ι' κ κ' B) := by
  refine continuous_pi fun ia => continuous_pi fun jb => ?_
  exact (continuous_apply jb.2).comp ((continuous_apply ia.2).comp
    ((continuous_apply jb.1).comp (continuous_apply ia.1)))

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem comp_one' : Matrix.comp ι ι κ κ B 1 = 1 := Matrix.comp_one

theorem comp_pow (M : Matrix ι ι (Matrix κ κ B)) (n : ℕ) :
    Matrix.comp ι ι κ κ B (M^n) = Matrix.comp ι ι κ κ B M^n := by
  induction n with
  | zero => simp [comp_one']
  | succ n ih => rw [pow_succ, comp_mul, ih, pow_succ]

def compPath (R : C(I, Matrix ι ι (Matrix κ κ B))) : C(I, Matrix (ι × κ) (ι × κ) B) :=
  ⟨fun t => Matrix.comp ι ι κ κ B (R t), continuous_comp.comp R.continuous⟩

theorem graded_comp {e f R S : Matrix ι ι (Matrix κ κ B)} (h : Proj.Graded e f R S) :
    Proj.Graded (Matrix.comp ι ι κ κ B e) (Matrix.comp ι ι κ κ B f)
      (Matrix.comp ι ι κ κ B R) (Matrix.comp ι ι κ κ B S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ * _ = _ * _
    rw [← comp_mul, ← comp_mul, h.ex.eq]
  · change _ * _ = _ * _
    rw [← comp_mul, ← comp_mul, h.fx.eq]
  · rw [← comp_mul, ← comp_mul, h.ey]
  · rw [← comp_mul, ← comp_mul, h.fy]

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

theorem SampleBounds.comp {e f : Matrix ι ι (Matrix κ κ B)} {R S : C(I, Matrix ι ι (Matrix κ κ B))}
    {J : Matrix ι ν (Matrix κ κ B)} {Cr B' : Matrix ν ι (Matrix κ κ B)} {p : Matrix ν ν (Matrix κ κ B)}
    {M δ : ℝ} (h : SampleBounds e f R S J Cr B' p M δ) :
    SampleBounds (Matrix.comp ι ι κ κ B e) (Matrix.comp ι ι κ κ B f) (compPath R) (compPath S)
      (Matrix.comp ι ν κ κ B J) (Matrix.comp ν ι κ κ B Cr) (Matrix.comp ν ι κ κ B B')
      (Matrix.comp ν ν κ κ B p) M δ where
  ee := by rw [← comp_mul, h.ee]
  ff := by rw [← comp_mul, h.ff]
  ef := by rw [← comp_mul, h.ef, comp_zero]
  fe := by rw [← comp_mul, h.fe, comp_zero]
  total := by rw [← comp_add, h.total, comp_one']
  ne := (norm_comp_le _).trans h.ne
  nf := (norm_comp_le _).trans h.nf
  graded t := graded_comp (h.graded t)
  normR t := (norm_comp_le _).trans (h.normR t)
  normS t := (norm_comp_le _).trans (h.normS t)
  comm t := by
    change ‖Matrix.comp ι ι κ κ B (R t)*Matrix.comp ι ι κ κ B (S t)-
      Matrix.comp ι ι κ κ B (S t)*Matrix.comp ι ι κ κ B (R t)‖ ≤ δ
    rw [← comp_mul, ← comp_mul, ← comp_sub]
    exact (norm_comp_le _).trans (h.comm t)
  sq t := by
    change ‖Matrix.comp ι ι κ κ B (S t)^2-(Matrix.comp ι ι κ κ B (R t)^2-
      Matrix.comp ι ι κ κ B (R t)^3)‖ ≤ δ
    rw [← comp_pow, ← comp_pow, ← comp_pow, ← comp_sub, ← comp_sub]
    exact (norm_comp_le _).trans (h.sq t)
  start := by
    have h0 := congrArg (Matrix.comp ι ι κ κ B) h.start
    rw [comp_zero] at h0
    exact h0
  read := by rw [← comp_mul, h.read, comp_one']
  factor := by
    have h0 := congrArg (Matrix.comp ι ι κ κ B) h.factor
    rw [comp_mul] at h0
    exact h0
  reads := by
    have h0 := congrArg (Matrix.comp ν ι κ κ B) h.reads
    rw [comp_mul] at h0
    exact h0
  image := by rw [← comp_mul, h.image]
  flat := by
    rw [← comp_mul, ← comp_sub]
    exact (norm_comp_le _).trans h.flat
  nJ := (norm_comp_le _).trans h.nJ
  nC := (norm_comp_le _).trans h.nC
  eJ := by rw [← comp_mul, h.eJ]
  Cf := by rw [← comp_mul, h.Cf, comp_zero]

end Flatten

end Bost.Finite

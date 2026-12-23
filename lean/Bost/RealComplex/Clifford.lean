module

public import Bost.RealComplex.ClutchCube

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

def lin (L : Fin n → Matrix κ κ ℂ) (y : Fin n → ℝ) : Matrix κ κ ℂ := ∑ j, (y j : ℂ) • L j

def IsCliff (L : Fin n → Matrix κ κ ℂ) : Prop :=
  ∀ y : Fin n → ℝ, lin L y * lin L y = -((∑ j, (y j : ℂ) ^ 2) • (1 : Matrix κ κ ℂ))

omit [Fintype κ] [DecidableEq κ] in
theorem lin_neg (L : Fin n → Matrix κ κ ℂ) (y : Fin n → ℝ) : lin L (-y) = -lin L y := by
  simp [lin, neg_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem lin_zero (L : Fin n → Matrix κ κ ℂ) : lin L 0 = 0 := by simp [lin]

omit [Fintype κ] [DecidableEq κ] in
theorem continuous_lin (L : Fin n → Matrix κ κ ℂ) : Continuous (lin L) :=
  continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (continuous_apply j)).smul continuous_const

abbrev Sph (d : ℕ) := {v : ℝ × (Fin d → ℝ) // v.1 ^ 2 + ∑ i, v.2 i ^ 2 = 1}

def north (d : ℕ) : Sph d := ⟨(1, 0), by simp⟩

theorem sph_sum (v : Sph d) : (v.1.1 : ℂ) ^ 2 + ∑ i, (v.1.2 i : ℂ) ^ 2 = 1 := by
  exact_mod_cast v.2

def sph (v : Fin d → ℝ) : Sph d :=
  ⟨(Bott.u v, Bott.y v), (Bott.sphereCoordinates d).property.1 v⟩

theorem continuous_sph : Continuous (sph (d := d)) :=
  (Bott.sphereCoordinates d).val.continuous.subtype_mk _

theorem sph_outer (v : Fin d → ℝ) (h : 1 ≤ ‖v‖) : sph v = north d :=
  Subtype.ext ((Bott.sphereCoordinates d).property.2 v h)

def sunit (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) (v : Sph n) : Gm κ where
  val := (v.1.1 : ℂ) • 1 + lin L v.1.2
  inv := (v.1.1 : ℂ) • 1 - lin L v.1.2
  val_inv := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hL v.1.2]
    match_scalars
    · linear_combination sph_sum v
    · ring
  inv_val := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hL v.1.2]
    match_scalars
    · linear_combination sph_sum v
    · ring

theorem continuous_sunit (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) :
    Continuous (sunit L hL) := by
  have hu : Continuous fun v : Sph n => (v.1.1 : ℂ) • (1 : Matrix κ κ ℂ) :=
    (Complex.continuous_ofReal.comp continuous_subtype_val.fst).smul continuous_const
  have hy : Continuous fun v : Sph n => lin L v.1.2 :=
    (continuous_lin L).comp continuous_subtype_val.snd
  exact Units.continuous_iff.mpr ⟨hu.add hy, hu.sub hy⟩

theorem sunit_north (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) : sunit L hL (north n) = 1 := by
  apply Units.ext
  change ((1 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) + lin L 0 = 1
  rw [lin_zero, Complex.ofReal_one, one_smul, add_zero]

def dblL (L : Fin n → Matrix κ κ ℂ) : Fin (n + 2) → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  Fin.cons (fromBlocks (-(Complex.I • 1)) 0 0 (Complex.I • 1))
    (Fin.cons (fromBlocks 0 (Complex.I • 1) (Complex.I • 1) 0)
      (fun j => fromBlocks 0 (Complex.I • L j) (-(Complex.I • L j)) 0))

omit [Fintype κ] in
theorem lin_dbl (L : Fin n → Matrix κ κ ℂ) (y : Fin (n + 2) → ℝ) :
    lin (dblL L) y =
      fromBlocks (-((Complex.I * y 0) • 1))
        ((Complex.I * y 1) • 1 + Complex.I • lin L (fun j => y j.succ.succ))
        ((Complex.I * y 1) • 1 - Complex.I • lin L (fun j => y j.succ.succ))
        ((Complex.I * y 0) • 1) := by
  have h (x : Fin n → ℝ) :
      ∑ j, (x j : ℂ) • fromBlocks 0 (Complex.I • L j) (-(Complex.I • L j)) 0 =
        fromBlocks 0 (Complex.I • lin L x) (-(Complex.I • lin L x)) 0 := by
    apply Matrix.ext
    rintro (a | a) (b | b)
    · simp [Matrix.sum_apply]
    · simp only [lin, Matrix.sum_apply, Matrix.smul_apply, fromBlocks_apply₁₂, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [lin, Matrix.sum_apply, Matrix.smul_apply, fromBlocks_apply₂₁, Matrix.neg_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [Matrix.sum_apply]
  rw [lin, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [dblL, Fin.cons_zero, Fin.cons_succ]
  rw [h, Fin.succ_zero_eq_one]
  simp only [fromBlocks_smul, fromBlocks_add, smul_neg, smul_smul, smul_zero, add_zero, zero_add,
    mul_comm _ Complex.I, sub_eq_add_neg]

theorem isCliff_dbl {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) : IsCliff (dblL L) := by
  intro y
  have hs : ∑ j, (y j : ℂ) ^ 2 =
      (y 0 : ℂ) ^ 2 + ((y 1 : ℂ) ^ 2 + ∑ j : Fin n, (y j.succ.succ : ℂ) ^ 2) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rfl
  have hx := hL (fun j => y j.succ.succ)
  rw [lin_dbl, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_neg, hs]
  simp only [smul_zero, neg_zero]
  congr 1 <;>
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, smul_add, smul_sub, smul_neg, neg_neg, hx] <;>
    match_scalars <;> first
    | ring1
    | linear_combination (y 0 : ℂ) ^ 2 * Complex.I_sq + (y 1 : ℂ) ^ 2 * Complex.I_sq +
        (∑ j : Fin n, (y j.succ.succ : ℂ) ^ 2) * Complex.I_sq

def phi (L : Fin n → Matrix κ κ ℂ) (v : Sph (n + 1)) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  fromBlocks ((v.1.1 : ℂ) • 1) ((v.1.2 0 : ℂ) • 1 + lin L (fun j => v.1.2 j.succ))
    ((v.1.2 0 : ℂ) • 1 - lin L (fun j => v.1.2 j.succ)) (-((v.1.1 : ℂ) • 1))

theorem phi_sq {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) (v : Sph (n + 1)) :
    phi L v * phi L v = 1 := by
  have hs : (v.1.1 : ℂ) ^ 2 + ((v.1.2 0 : ℂ) ^ 2 + ∑ j : Fin n, (v.1.2 j.succ : ℂ) ^ 2) = 1 := by
    rw [← sph_sum v, Fin.sum_univ_succ]
  have hx := hL (fun j => v.1.2 j.succ)
  rw [phi, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;>
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, smul_add, smul_sub, smul_neg, neg_neg, hx] <;>
    match_scalars <;> first
    | ring1
    | linear_combination hs

def pr {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) (v : Sph (n + 1)) : Proj ℂ κ :=
  ⟨(1 / 2 : ℂ) • (1 + phi L v), by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, phi_sq hL]
    module⟩

theorem continuous_pr {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) : Continuous (pr hL) := by
  have hu : Continuous fun v : Sph (n + 1) => (v.1.1 : ℂ) • (1 : Matrix κ κ ℂ) :=
    (Complex.continuous_ofReal.comp continuous_subtype_val.fst).smul continuous_const
  have h0 : Continuous fun v : Sph (n + 1) => (v.1.2 0 : ℂ) • (1 : Matrix κ κ ℂ) :=
    (Complex.continuous_ofReal.comp
      ((continuous_apply 0).comp continuous_subtype_val.snd)).smul continuous_const
  have hy : Continuous fun v : Sph (n + 1) => lin L (fun j => v.1.2 j.succ) :=
    (continuous_lin L).comp (continuous_pi fun j =>
      (continuous_apply j.succ).comp continuous_subtype_val.snd)
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.add (hu.matrix_fromBlocks (h0.add hy) (h0.sub hy) hu.neg)).const_smul (1 / 2 : ℂ)

theorem pr_north {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) :
    pr hL (north (n + 1)) = reference ℂ κ := by
  apply Subtype.ext
  change (1 / 2 : ℂ) • (1 + fromBlocks (((1 : ℝ) : ℂ) • 1) (((0 : ℝ) : ℂ) • 1 + lin L 0)
    (((0 : ℝ) : ℂ) • 1 - lin L 0) (-(((1 : ℝ) : ℂ) • 1))) = base κ ℂ
  simp only [lin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero,
    sub_zero]
  rw [base, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
  simp only [add_zero, add_neg_cancel, smul_zero]
  congr 1
  module

def prCube {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) {M : Type}
    (w : GenLoop M (Sph (n + 1)) (north (n + 1))) : Cubes ℂ κ M :=
  post (pr hL) (continuous_pr hL) (pr_north hL) w

def cubeVec {M : Type} (x : M → I) : M → ℝ := fun j => 2 * (2 * (x j : ℝ) - 1)

theorem continuous_cubeVec {M : Type} : Continuous (cubeVec (M := M)) := by
  unfold cubeVec
  fun_prop

theorem two_le_abs {t : I} (h : t = 0 ∨ t = 1) : |2 * (2 * (t : ℝ) - 1)| = 2 := by
  rcases h with rfl | rfl <;> norm_num

theorem cubeVec_outer {x : Fin d → I} (hx : x ∈ Cube.boundary (Fin d)) : 1 ≤ ‖cubeVec x‖ := by
  obtain ⟨i, hi⟩ := hx
  refine le_trans ?_ (norm_le_pi_norm _ i)
  change 1 ≤ |2 * (2 * (x i : ℝ) - 1)|
  rw [two_le_abs hi]
  exact one_le_two

def cunit (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) : C((Fin n → I), Gm κ) :=
  ⟨fun x => sunit L hL (sph (cubeVec x)),
    (continuous_sunit L hL).comp (continuous_sph.comp continuous_cubeVec)⟩

theorem cunit_boundary (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) :
    ∀ x ∈ Cube.boundary (Fin n), cunit L hL x = 1 := fun x hx => by
  change sunit L hL (sph (cubeVec x)) = 1
  rw [sph_outer _ (cubeVec_outer hx), sunit_north]

def qcube (L : Fin n → Matrix κ κ ℂ) (hL : IsCliff L) : Cubes ℂ κ (Fin n ⊕ Unit) :=
  dcube (cunit L hL) (cunit_boundary L hL)

end Bost.RealComplex

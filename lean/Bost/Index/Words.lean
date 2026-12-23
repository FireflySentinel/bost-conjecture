module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

namespace Bost.Index

inductive Letter
  | h
  | y
  | o
  deriving DecidableEq

abbrev Word := FreeAlgebra ℤ Letter

namespace Word

abbrev gen (l : Letter) : Word := FreeAlgebra.ι ℤ l

def parGen : Letter → Word
  | .h => -gen .h
  | .y => gen .y
  | .o => gen .o

def par : Word →ₐ[ℤ] Word := FreeAlgebra.lift ℤ parGen

@[simp] theorem par_gen_h : par (gen .h) = -gen .h := by
  simp [par, gen, parGen]

@[simp] theorem par_gen_y : par (gen .y) = gen .y := by
  simp [par, gen, parGen]

@[simp] theorem par_gen_o : par (gen .o) = gen .o := by
  simp [par, gen, parGen]

theorem par_par (a : Word) : par (par a) = a := by
  have : par.comp par = AlgHom.id ℤ Word := by
    ext l
    cases l <;> simp [par, parGen]
  exact congrArg (fun φ : Word →ₐ[ℤ] Word => φ a) this

theorem ext_leibniz (τ : Word →+* Word) {D₁ D₂ : Word →+ Word}
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + τ a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + τ a * D₂ b)
    (hg : ∀ l, D₁ (gen l) = D₂ (gen l)) : D₁ = D₂ := by
  have hone : ∀ D : Word →+ Word, (∀ a b, D (a * b) = D a * b + τ a * D b) → D 1 = 0 := by
    intro D hD
    have := hD 1 1
    simp only [mul_one, map_one, one_mul] at this
    have h2 : D 1 + D 1 - D 1 = D 1 - D 1 := by rw [← this]
    simpa using h2
  ext a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_intCast, ← zsmul_one, map_zsmul, map_zsmul, hone D₁ h₁, hone D₂ h₂]
  | grade1 l => exact hg l
  | mul a b ha hb => rw [h₁, h₂, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

def twistGen (v : Letter → Word) (l : Letter) : Matrix (Fin 2) (Fin 2) Word :=
  !![par (gen l), v l; 0, gen l]

def twist (v : Letter → Word) : Word →ₐ[ℤ] Matrix (Fin 2) (Fin 2) Word :=
  FreeAlgebra.lift ℤ (twistGen v)

theorem twist_entries (v : Letter → Word) (a : Word) :
    twist v a 0 0 = par a ∧ twist v a 1 0 = 0 ∧ twist v a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    simp [Matrix.algebraMap_matrix_apply]
  | grade1 l =>
    simp [twist, twistGen, gen]
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp
  | add a b ha hb =>
    simp only [map_add, Matrix.add_apply]
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp

def der (v : Letter → Word) : Word →+ Word where
  toFun a := twist v a 0 1
  map_zero' := by simp
  map_add' a b := by simp

theorem der_mul (v : Letter → Word) (a b : Word) :
    der v (a * b) = der v a * b + par a * der v b := by
  change twist v (a * b) 0 1 = twist v a 0 1 * b + par a * twist v b 0 1
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (twist_entries v a).1,
    (twist_entries v b).2.2]
  abel

theorem der_gen (v : Letter → Word) (l : Letter) : der v (gen l) = v l := by
  change twist v (gen l) 0 1 = v l
  simp [twist, twistGen, gen]

def d₀Gen : Letter → Word
  | .h => gen .y
  | .y => gen .o * gen .h - gen .h * gen .o
  | .o => 0

def d₁Gen : Letter → Word
  | .h => -1
  | .y => 0
  | .o => 0

abbrev d₀ : Word →+ Word := der d₀Gen

abbrev d₁ : Word →+ Word := der d₁Gen

theorem d₀_mul (a b : Word) : d₀ (a * b) = d₀ a * b + par a * d₀ b := der_mul _ a b

theorem d₁_mul (a b : Word) : d₁ (a * b) = d₁ a * b + par a * d₁ b := der_mul _ a b

@[simp] theorem d₀_h : d₀ (gen .h) = gen .y := der_gen _ _
@[simp] theorem d₀_y : d₀ (gen .y) = gen .o * gen .h - gen .h * gen .o := der_gen _ _
@[simp] theorem d₀_o : d₀ (gen .o) = 0 := der_gen _ _
@[simp] theorem d₁_h : d₁ (gen .h) = -1 := der_gen _ _
@[simp] theorem d₁_y : d₁ (gen .y) = 0 := der_gen _ _
@[simp] theorem d₁_o : d₁ (gen .o) = 0 := der_gen _ _

theorem der_one (v : Letter → Word) : der v 1 = 0 := by
  have := der_mul v 1 1
  simp only [mul_one, map_one, one_mul] at this
  have h2 : der v 1 + der v 1 - der v 1 = der v 1 - der v 1 := by rw [← this]
  simpa using h2

@[simp] theorem d₀_one : d₀ 1 = 0 := der_one _

@[simp] theorem d₁_one : d₁ 1 = 0 := der_one _

def parHom : Word →+ Word := (par : Word →+* Word).toAddMonoidHom

def conj (D : Word →+ Word) : Word →+ Word := parHom.comp (D.comp parHom)

theorem conj_apply (D : Word →+ Word) (a : Word) : conj D a = par (D (par a)) := rfl

theorem conj_mul (v : Letter → Word) (a b : Word) :
    conj (der v) (a * b) = conj (der v) a * b + par a * conj (der v) b := by
  simp only [conj_apply, map_mul, der_mul, map_add, par_par]

theorem neg_der_mul (v : Letter → Word) (a b : Word) :
    (-der v) (a * b) = (-der v) a * b + par a * (-der v) b := by
  simp only [AddMonoidHom.neg_apply, der_mul, neg_add, mul_neg, neg_mul]

theorem der_par_of (v : Letter → Word) (hv : ∀ l, par (der v (par (gen l))) = -v l) (a : Word) :
    der v (par a) = -par (der v a) := by
  have h := ext_leibniz (par : Word →+* Word) (D₁ := conj (der v)) (D₂ := -der v)
    (conj_mul v) (neg_der_mul v) (fun l => by rw [conj_apply, hv l, AddMonoidHom.neg_apply, der_gen])
  have h' := congrArg (fun f : Word →+ Word => f a) h
  simp only [conj_apply, AddMonoidHom.neg_apply] at h'
  calc der v (par a) = par (par (der v (par a))) := (par_par _).symm
    _ = par (-der v a) := by rw [h']
    _ = -par (der v a) := map_neg _ _

theorem d₀_par (a : Word) : d₀ (par a) = -par (d₀ a) := by
  refine der_par_of d₀Gen (fun l => ?_) a
  cases l
  · simp only [par_gen_h, map_neg, d₀_h, par_gen_y]; rfl
  · simp only [par_gen_y, d₀_y, map_sub, map_mul, par_gen_o, par_gen_h]
    simp only [d₀Gen]; noncomm_ring
  · simp [d₀Gen]

theorem d₁_par (a : Word) : d₁ (par a) = -par (d₁ a) := by
  refine der_par_of d₁Gen (fun l => ?_) a
  cases l
  · simp [d₁Gen]
  · simp [d₁Gen]
  · simp [d₁Gen]

def adO : Word →+ Word where
  toFun a := gen .o * a - a * gen .o
  map_zero' := by simp
  map_add' a b := by noncomm_ring

theorem adO_apply (a : Word) : adO a = gen .o * a - a * gen .o := rfl

theorem adO_mul (a b : Word) : adO (a * b) = adO a * b + RingHom.id Word a * adO b := by
  simp only [adO_apply, RingHom.id_apply]
  noncomm_ring

theorem d₀_d₀ (a : Word) : d₀ (d₀ a) = gen .o * a - a * gen .o := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₀.comp d₀) (D₂ := adO)
    (fun a b => by
      simp only [AddMonoidHom.comp_apply, d₀_mul, map_add, d₀_par, par_par, RingHom.id_apply]
      noncomm_ring)
    adO_mul
    (fun l => by
      cases l
      · simp only [AddMonoidHom.comp_apply, d₀_h, d₀_y, adO_apply]
      · simp only [AddMonoidHom.comp_apply, d₀_y, map_sub, d₀_mul, d₀_o, d₀_h, par_gen_o,
          par_gen_h, adO_apply]
        noncomm_ring
      · simp only [AddMonoidHom.comp_apply, d₀_o, map_zero, adO_apply, sub_self])
  exact congrArg (fun f : Word →+ Word => f a) h

theorem d₁_d₁ (a : Word) : d₁ (d₁ a) = 0 := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₁.comp d₁) (D₂ := 0)
    (fun a b => by
      simp only [AddMonoidHom.comp_apply, d₁_mul, map_add, d₁_par, par_par, RingHom.id_apply]
      noncomm_ring)
    (fun a b => by simp)
    (fun l => by
      cases l
      · simp only [AddMonoidHom.comp_apply, d₁_h, map_neg, d₁_one, neg_zero,
          AddMonoidHom.zero_apply]
      · simp only [AddMonoidHom.comp_apply, d₁_y, map_zero, AddMonoidHom.zero_apply]
      · simp only [AddMonoidHom.comp_apply, d₁_o, map_zero, AddMonoidHom.zero_apply])
  exact congrArg (fun f : Word →+ Word => f a) h

theorem d₀_d₁ (a : Word) : d₀ (d₁ a) + d₁ (d₀ a) = 0 := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₀.comp d₁ + d₁.comp d₀) (D₂ := 0)
    (fun a b => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, d₀_mul, d₁_mul, map_add,
        d₀_par, d₁_par, par_par, RingHom.id_apply]
      noncomm_ring)
    (fun a b => by simp)
    (fun l => by
      cases l
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, d₁_h, map_neg, d₀_one,
          neg_zero, d₀_h, d₁_y, add_zero, AddMonoidHom.zero_apply]
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, d₁_y, map_zero, d₀_y,
          map_sub, d₁_mul, d₁_o, d₁_h, par_gen_o, par_gen_h, AddMonoidHom.zero_apply]
        noncomm_ring
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, d₁_o, map_zero, d₀_o,
          add_zero, AddMonoidHom.zero_apply])
  exact congrArg (fun f : Word →+ Word => f a) h

end Word

end Bost.Index

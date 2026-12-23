module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Group

@[expose] public section

open scoped BigOperators

namespace Bost.Analytic

variable {G X : Type*} [Group G] [MulAction G X]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)

def inducedLabel (x y : X) (h : MulAction.stabilizer G o) : G :=
  s x * h.val * (s y)⁻¹

include hs in
theorem inducedLabel_smul (x y : X) (h : MulAction.stabilizer G o) :
    inducedLabel o s x y h • y = x := by
  have hh : h.val • o = o := h.property
  calc
    inducedLabel o s x y h • y = inducedLabel o s x y h • (s y • o) :=
      congrArg (fun t => inducedLabel o s x y h • t) (hs y).symm
    _ = x := by rw [inducedLabel, mul_smul, inv_smul_smul, mul_smul, hh, hs x]

theorem inducedLabel_mul (x y z : X) (h k : MulAction.stabilizer G o) :
    inducedLabel o s x y h * inducedLabel o s y z k = inducedLabel o s x z (h * k) := by
  simp only [inducedLabel, Subgroup.coe_mul]
  group

theorem inducedLabel_inv_mul_rep (x y : X) (h : MulAction.stabilizer G o) :
    (inducedLabel o s x y h)⁻¹ * s x = s y * h.val⁻¹ := by
  unfold inducedLabel
  group

def inducedCoordinates (x : X) : G ≃ X × (MulAction.stabilizer G o) where
  toFun g :=
    (g⁻¹ • x, ⟨(s x)⁻¹ * g * s (g⁻¹ • x), by
      change ((s x)⁻¹ * g * s (g⁻¹ • x)) • o = o
      rw [mul_smul, hs, mul_smul, smul_inv_smul]
      exact (congrArg (fun t => (s x)⁻¹ • t) (hs x).symm).trans (inv_smul_smul _ _)⟩)
  invFun z := inducedLabel o s x z.1 z.2
  left_inv g := by
    dsimp [inducedLabel]
    group
  right_inv z := by
    have h : (inducedLabel o s x z.1 z.2)⁻¹ • x = z.1 := by
      exact (congrArg (fun t => (inducedLabel o s x z.1 z.2)⁻¹ • t)
        (inducedLabel_smul o s hs x z.1 z.2).symm).trans (inv_smul_smul _ _)
    refine Prod.ext h (Subtype.ext ?_)
    change (s x)⁻¹ * inducedLabel o s x z.1 z.2 *
      s ((inducedLabel o s x z.1 z.2)⁻¹ • x) = z.2.val
    rw [h, inducedLabel]
    group

@[simp] theorem inducedCoordinates_symm_apply (x y : X) (h : MulAction.stabilizer G o) :
    (inducedCoordinates o s hs x).symm (y, h) = inducedLabel o s x y h := rfl

section Product

variable {C : Type*} [Mul C] (action : MulAction.stabilizer G o → C → C)
    (a b : G → G → C)
    (hb : ∀ (k t : G) (h : MulAction.stabilizer G o), b k (t * h.val⁻¹) = action h (b k t))

include hb in
theorem inducedCoefficient_mul (x y z : X) (h l : MulAction.stabilizer G o) :
    a (inducedLabel o s x y h) (s x) *
      b ((inducedLabel o s x y h)⁻¹ * inducedLabel o s x z l)
        ((inducedLabel o s x y h)⁻¹ * s x) =
    a (inducedLabel o s x y h) (s x) *
      action h (b (inducedLabel o s y z (h⁻¹ * l)) (s y)) := by
  have he : inducedLabel o s x z l =
      inducedLabel o s x y h * inducedLabel o s y z (h⁻¹ * l) := by
    rw [inducedLabel_mul, mul_inv_cancel_left]
  rw [he, inv_mul_cancel_left, inducedLabel_inv_mul_rep, hb]

end Product

end Bost.Analytic

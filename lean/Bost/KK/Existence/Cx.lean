module

public import Bost.KK.Existence.RealForm
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex

def Cx (V : Type*) := V × V

namespace Cx

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

instance : AddCommGroup (Cx V) := inferInstanceAs (AddCommGroup (V × V))

def mk (x y : V) : Cx V := (x, y)

def fst (z : Cx V) : V := Prod.fst (α := V) (β := V) z

def snd (z : Cx V) : V := Prod.snd (α := V) (β := V) z

omit [AddCommGroup V] [Module ℝ V] in
@[simp] theorem fst_mk (x y : V) : fst (mk x y) = x := rfl

omit [AddCommGroup V] [Module ℝ V] in
@[simp] theorem snd_mk (x y : V) : snd (mk x y) = y := rfl

omit [AddCommGroup V] [Module ℝ V] in
@[ext] theorem ext {z w : Cx V} (h₁ : fst z = fst w) (h₂ : snd z = snd w) : z = w :=
  Prod.ext (α := V) (β := V) h₁ h₂

omit [Module ℝ V] in
@[simp] theorem fst_add (z w : Cx V) : fst (z + w) = fst z + fst w := rfl

omit [Module ℝ V] in
@[simp] theorem snd_add (z w : Cx V) : snd (z + w) = snd z + snd w := rfl

omit [Module ℝ V] in
@[simp] theorem fst_zero : fst (0 : Cx V) = 0 := rfl

omit [Module ℝ V] in
@[simp] theorem snd_zero : snd (0 : Cx V) = 0 := rfl

omit [Module ℝ V] in
@[simp] theorem fst_neg (z : Cx V) : fst (-z) = -fst z := rfl

omit [Module ℝ V] in
@[simp] theorem snd_neg (z : Cx V) : snd (-z) = -snd z := rfl

omit [Module ℝ V] in
@[simp] theorem fst_sub (z w : Cx V) : fst (z - w) = fst z - fst w := rfl

omit [Module ℝ V] in
@[simp] theorem snd_sub (z w : Cx V) : snd (z - w) = snd z - snd w := rfl

instance : SMul ℂ (Cx V) :=
  ⟨fun c z => mk (c.re • fst z - c.im • snd z) (c.im • fst z + c.re • snd z)⟩

@[simp] theorem fst_smul (c : ℂ) (z : Cx V) : fst (c • z) = c.re • fst z - c.im • snd z := rfl

@[simp] theorem snd_smul (c : ℂ) (z : Cx V) : snd (c • z) = c.im • fst z + c.re • snd z := rfl

instance : Module ℂ (Cx V) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by ext <;> simp [mul_re, mul_im] <;> module
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp <;> module
  add_smul c d z := by ext <;> simp [add_re, add_im] <;> module
  zero_smul z := by ext <;> simp

end Cx

end Bost.KK.Existence

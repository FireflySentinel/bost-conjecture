module

public import Definitions.KDefs

@[expose] public section

open scoped unitInterval Topology

noncomputable section

namespace Bost.Spec

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

section Algebra

variable {A : Type*} [Ring A]

def upper (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 x 0 1

def lower (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 0 x 1

def turn (x : Matrix ι ι A) := upper (-x) * lower x * upper (-x)

def turnUnit (x : Matrix ι ι A) : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ := by
  have hu (y : Matrix ι ι A) : upper y * upper (-y) = 1 := by
    simp [upper,fromBlocks_multiply,fromBlocks_one]
  have hl (y : Matrix ι ι A) : lower y * lower (-y) = 1 := by
    simp [lower,fromBlocks_multiply,fromBlocks_one]
  have hc (y : Matrix ι ι A) : turn y * turn (-y) = 1 := by
    have h := hu (-y)
    rw [neg_neg] at h
    unfold turn
    rw [neg_neg,mul_assoc (upper y),← mul_assoc _ (upper y),
      mul_assoc _ (upper (-y)),h,mul_one,mul_assoc _ (lower y),
      ← mul_assoc (lower y),hl,one_mul,h]
  exact ⟨turn x, turn (-x), hc x, by simpa only [neg_neg] using hc (-x)⟩

def base (ι : Type) [DecidableEq ι] (A : Type*) [Ring A] : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  fromBlocks (1 : Matrix ι ι A) 0 0 0

end Algebra

end Bost.Spec

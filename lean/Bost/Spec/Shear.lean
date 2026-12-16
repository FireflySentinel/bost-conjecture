import Bost.KRadial
/-! # Replacing the second idempotent by a fixed base point -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

/-- Matrices over `ℓ¹(G; 𝕜)`. -/
abbrev Mat (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) :=
  Matrix ι ι (Ell1 G 𝕜)

section Algebra
variable {A : Type*} [Ring A]

/-- The block matrix `[[1, x], [0, 1]]`. -/
def upper (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 x 0 1
/-- The block matrix `[[1, 0], [x, 1]]`. -/
def lower (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 0 x 1
/-- The product of three shears. It is `[[0, -1], [1, 0]]` at `x = 1`. -/
def turn (x : Matrix ι ι A) := upper (-x) * lower x * upper (-x)

@[simp] theorem upper_cancel (x : Matrix ι ι A) : upper x * upper (-x) = 1 := by
  simp [upper,fromBlocks_multiply,fromBlocks_one]

@[simp] theorem lower_cancel (x : Matrix ι ι A) : lower x * lower (-x) = 1 := by
  simp [lower,fromBlocks_multiply,fromBlocks_one]

@[simp] theorem turn_cancel (x : Matrix ι ι A) : turn x * turn (-x) = 1 := by
  have hu := upper_cancel (-x)
  rw [neg_neg] at hu
  unfold turn
  rw [neg_neg,mul_assoc (upper x),← mul_assoc _ (upper x),
      mul_assoc _ (upper (-x)),hu,mul_one,mul_assoc _ (lower x),
      ← mul_assoc (lower x),lower_cancel,one_mul,hu]

@[simp] theorem turn_zero : turn (0 : Matrix ι ι A) = 1 := by
  simp [turn,upper,lower,fromBlocks_one]

theorem comp_idem {q : Matrix ι ι A} (hq : q * q = q) : (1-q)*(1-q) = 1-q := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hq,sub_self,sub_zero]

theorem turn_idem {x : Matrix ι ι A} (h : x*x=x) :
    turn x = fromBlocks (1-x) (-x) x (1-x) := by
  simp [turn,upper,lower,fromBlocks_multiply,h,sub_eq_add_neg,add_mul,add_comm]

/-- The projection `diag(1, 0)`, the reference idempotent. -/
def base (ι : Type) [DecidableEq ι] (A : Type*) [Ring A] : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  fromBlocks (1 : Matrix ι ι A) 0 0 0

end Algebra

/-- The conjugate of `diag(p, 1 - q)` by `turn (s • (1 - q))`. At `s = 1` it represents the difference
`[p] - [q]`, and it is the reference idempotent when `p = q`. -/
def conjugate (s : ℝ) (p q : Mat 𝕜 G ι) :=
  turn (s • (1-q)) * fromBlocks p 0 0 (1-q) * turn (-(s • (1-q)))

theorem conjugate_idem {p q : Mat 𝕜 G ι} (hp : p*p=p) (hq : q*q=q) (s : ℝ) :
    conjugate s p q * conjugate s p q = conjugate s p q := by
  let x := s • (1-q)
  let m := fromBlocks p (0 : Mat 𝕜 G ι) (0 : Mat 𝕜 G ι) (1-q)
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,comp_idem hq]
  have ht := turn_cancel (-x)
  rw [neg_neg] at ht
  change turn x * m * turn (-x) * (turn x * m * turn (-x)) = _
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-x)),ht,mul_one,mul_assoc (turn x) m m,hm]
  rfl

@[simp] theorem conjugate_zero (p q : Mat 𝕜 G ι) :
    conjugate 0 p q = fromBlocks p 0 0 (1-q) := by simp [conjugate]

theorem conjugate_self {q : Mat 𝕜 G ι} (hq : q*q=q) :
    conjugate 1 q q = base ι (Ell1 G 𝕜) := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,← sub_eq_add_neg,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [conjugate,one_smul,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [base,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,hq,neg_mul,mul_neg,comp_idem hq,
    neg_neg,add_sub_cancel]
  simp only [neg_zero]

end Bost.Spec

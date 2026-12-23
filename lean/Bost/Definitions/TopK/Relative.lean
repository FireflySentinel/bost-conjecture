module

public import Definitions.Spec.Shear

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

section

variable {A : Type*} [Ring A]

abbrev Proj (A : Type*) [Ring A] (ι : Type) [Fintype ι] :=
  {p : Matrix (ι ⊕ ι) (ι ⊕ ι) A // p * p = p}

def reference (A : Type*) [Ring A] (ι : Type) [Fintype ι] [DecidableEq ι] : Proj A ι :=
  ⟨base ι A,by simp [base,fromBlocks_multiply]⟩

def difference (p q : Matrix ι ι A) :=
  turn (1-q) * fromBlocks p 0 0 (1-q) * turn (-(1-q))

def relativeDifference (p q : {p : Matrix ι ι A // p * p = p}) :
    {r : Proj A ι // p = q → r = reference A ι} := by
  refine ⟨⟨difference p.val q.val, ?_⟩, ?_⟩
  · let m := fromBlocks p.val (0 : Matrix ι ι A) (0 : Matrix ι ι A) (1-q.val)
    have hq : (1-q.val)*(1-q.val) = 1-q.val :=
      (show IsIdempotentElem q.val from q.property).one_sub
    have hm : m * m = m := by simp [m,fromBlocks_multiply,p.property,hq]
    have ht := (turnUnit (1-q.val)).inv_val
    change turn (-(1-q.val)) * turn (1-q.val) = 1 at ht
    unfold difference
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-(1-q.val))),ht,mul_one,
      mul_assoc (turn (1-q.val)) m m,hm]
  · intro hpq
    subst p
    apply Subtype.ext
    let w := q.val
    change difference w w = base ι A
    have hq : w*w=w := q.property
    have hc : (1-w)*(1-w) = 1-w := (show IsIdempotentElem w from hq).one_sub
    have turn_projection (x : Matrix ι ι A) (hx : x*x=x) :
        turn x = fromBlocks (1-x) (-x) x (1-x) := by
      simp [turn,upper,lower,fromBlocks_multiply,hx,sub_eq_add_neg,add_mul,add_comm]
    have ht := turn_projection (1-w) hc
    rw [sub_sub_cancel] at ht
    have h₁ : w*(1-w) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
    have h₂ : (1-w)*w = 0 := by rw [sub_mul,one_mul,hq,sub_self]
    have hs : ∀ x y : Matrix ι ι A, x + -y = x - y := fun x y => (sub_eq_add_neg x y).symm
    have h' : turn (-(1-w)) = fromBlocks w (1-w) (-(1-w)) w := by
      simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
        add_zero,zero_add,mul_neg,hc,hs,sub_sub_cancel,h₁]
      rw [zero_sub,neg_mul,hc,add_comm (-(1-w)),← sub_eq_add_neg,sub_sub_cancel]
    rw [difference,ht,h',fromBlocks_multiply,fromBlocks_multiply]
    simp only [base,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,hq,neg_mul,mul_neg,hc,
      neg_neg,add_sub_cancel,neg_zero]

end

variable {A : Type*} [NormedRing A]

def differenceMap (p q : C(Z, Matrix ι ι A)) : C(Z, Matrix (ι ⊕ ι) (ι ⊕ ι) A) where
  toFun z := difference (p z) (q z)
  continuous_toFun := by
    have turnContinuous {x : Z → Matrix ι ι A} (h : Continuous x) :
        Continuous fun z => turn (x z) := by
      have hu : Continuous fun z => upper (-(x z)) :=
        continuous_const.matrix_fromBlocks h.neg continuous_const continuous_const
      have hl : Continuous fun z => lower (x z) :=
        continuous_const.matrix_fromBlocks continuous_const h continuous_const
      exact (hu.mul hl).mul hu
    have hn : Continuous (fun z : Z => 1 - q z) := continuous_const.sub q.continuous
    exact ((turnContinuous hn).mul
      (p.continuous.matrix_fromBlocks continuous_const continuous_const hn)).mul (turnContinuous hn.neg)

end Bost.TopK

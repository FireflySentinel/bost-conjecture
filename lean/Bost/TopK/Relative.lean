module

public import Definitions.TopK.Relative

public import Bost.Spec.Shear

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

theorem base_idem (A : Type*) [Ring A] (ι : Type) [Fintype ι] [DecidableEq ι] :
    base ι A * base ι A = base ι A := by
  simp [base,fromBlocks_multiply]

theorem difference_idem {p q : Matrix ι ι A} (hp : p*p=p) (hq : q*q=q) :
    difference p q * difference p q = difference p q := by
  let m := fromBlocks p (0 : Matrix ι ι A) (0 : Matrix ι ι A) (1-q)
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,comp_idem hq]
  have ht := turn_cancel (-(1-q))
  rw [neg_neg] at ht
  unfold difference
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-(1-q))),ht,mul_one,mul_assoc (turn (1-q)) m m,hm]

theorem difference_self {q : Matrix ι ι A} (hq : q*q=q) :
    difference q q = base ι A := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have hs : ∀ x y : Matrix ι ι A, x + -y = x - y := fun x y => (sub_eq_add_neg x y).symm
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,hs,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [difference,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [base,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,hq,neg_mul,mul_neg,comp_idem hq,
    neg_neg,add_sub_cancel,neg_zero]

end

variable {A : Type*} [NormedRing A]

theorem continuous_turn {x : Z → Matrix ι ι A} (h : Continuous x) :
    Continuous fun z => turn (x z) := by
  have hu : Continuous fun z => upper (-(x z)) :=
    continuous_const.matrix_fromBlocks h.neg continuous_const continuous_const
  have hl : Continuous fun z => lower (x z) :=
    continuous_const.matrix_fromBlocks continuous_const h continuous_const
  exact (hu.mul hl).mul hu

theorem continuous_difference {p q : Z → Matrix ι ι A} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => difference (p z) (q z) := by
  have hn : Continuous fun z => 1 - q z := continuous_const.sub hq
  exact ((continuous_turn hn).mul
    (hp.matrix_fromBlocks continuous_const continuous_const hn)).mul (continuous_turn hn.neg)

end Bost.TopK

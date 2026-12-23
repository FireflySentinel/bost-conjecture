module

public import Bost.Spec.Normalize

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

def double (p q : Mat 𝕜 G ι) :=
  fromBlocks (q*p*q + (1-q)) (q*p*(1-q)) ((1-q)*p*q) ((1-q)*p*(1-q))

theorem conjugate_formula (p q : Mat 𝕜 G ι) (hq : q*q=q) :
    conjugate 1 p q = double p q := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,← sub_eq_add_neg,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [conjugate,one_smul,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [double,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,neg_mul,mul_neg,comp_idem hq,
    neg_neg,neg_zero]

theorem normPair_p (c : Fam 𝕜 G X V ι) (z : V) :
    (normPair c).p z = double (c.p z) (c.q z) :=
  conjugate_formula _ _ (c.idem_q z)

theorem double_reindex (e : ι ≃ κ) (p q : Mat 𝕜 G κ) :
    double (p.submatrix e e) (q.submatrix e e) =
    (double p q).submatrix (Equiv.sumCongr e e) (Equiv.sumCongr e e) := by
  have hs : 1 - q.submatrix e e = (1-q).submatrix e e := by
    rw [show (1 : Mat 𝕜 G ι) = (1 : Mat 𝕜 G κ).submatrix e e from (submatrix_one_equiv e).symm]; rfl
  simp only [double,hs,submatrix_mul_equiv]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

omit [Fintype ι] [Fintype κ] in
theorem sub_diag (q : Mat 𝕜 G ι) (q' : Mat 𝕜 G κ) :
    1 - fromBlocks q 0 0 q' = fromBlocks (1-q) 0 0 (1-q') := by
  rw [← fromBlocks_one]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem double_blocks (p q : Mat 𝕜 G ι) (p' q' : Mat 𝕜 G κ) :
    double (fromBlocks p 0 0 p') (fromBlocks q 0 0 q') =
      (fromBlocks (double p q) 0 0 (double p' q')).submatrix
        (Equiv.sumSumSumComm ι κ ι κ) (Equiv.sumSumSumComm ι κ ι κ) := by
  simp only [double,sub_diag,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,fromBlocks_add]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

def perm (ι : Type) : (ι ⊕ ι) ⊕ (ι ⊕ ι) ≃ (ι ⊕ ι) ⊕ (ι ⊕ ι) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr (.inl i)
    | .inr (.inl i) => .inr (.inr i)
    | .inr (.inr i) => .inl (.inr i)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr i) => .inr (.inl i)
    | .inl (.inr i) => .inr (.inr i)
  left_inv := by rintro ((i|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|i)|(i|i)) <;> rfl

theorem double_base (p : Mat 𝕜 G (ι ⊕ ι)) :
    double p (base ι (Ell1 G 𝕜)) =
      (fromBlocks p 0 0 (base ι (Ell1 G 𝕜))).submatrix (perm ι) (perm ι) := by
  rw [← fromBlocks_toBlocks p]
  simp only [double,base,sub_diag,sub_self,sub_zero,fromBlocks_multiply,mul_zero,zero_mul,
    one_mul,mul_one,add_zero,zero_add,fromBlocks_add]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

end Bost.Spec

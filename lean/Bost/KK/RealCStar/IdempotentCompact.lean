module

public import Bost.KK.RealCStar.IdempotentOrthogonal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

open scoped Ring

variable {D : Type*} [Ring D] [StarRing D] (J : TwoSidedIdeal D)
  (hstar : ∀ {x : D}, x ∈ J → star x ∈ J)

include hstar in
theorem orthogonalIdempotent_sub_mem (p q : D) (hpq : p-q ∈ J)
    (hp : IsUnit (idempotentSymmetric p)) (hq : IsUnit (idempotentSymmetric q)) :
    orthogonalIdempotent p - orthogonalIdempotent q ∈ J := by
  let a := idempotentSymmetric p
  let b := idempotentSymmetric q
  have hab : a-b ∈ J := by
    have h := J.add_mem hpq (hstar hpq)
    rw [star_sub] at h
    convert h using 1
    change p+star p-1-(q+star q-1)=p-q+(star p-star q)
    abel
  have hba : b-a ∈ J := by
    rw [← neg_sub]
    exact J.neg_mem hab
  have hi : a⁻¹ʳ-b⁻¹ʳ = a⁻¹ʳ*(b-a)*b⁻¹ʳ := by
    rw [mul_sub,sub_mul,Ring.inverse_mul_cancel a hp,one_mul]
    rw [mul_assoc,Ring.mul_inverse_cancel b hq,mul_one]
  have hij : a⁻¹ʳ-b⁻¹ʳ ∈ J := by
    rw [hi]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hba)
  change p*a⁻¹ʳ-q*b⁻¹ʳ ∈ J
  have h₁ : (p-q)*a⁻¹ʳ ∈ J := J.mul_mem_right _ _ hpq
  have h₂ : q*(a⁻¹ʳ-b⁻¹ʳ) ∈ J := J.mul_mem_left _ _ hij
  have h := J.add_mem h₁ h₂
  convert h using 1
  noncomm_ring

end Bost.KK.RealCStar

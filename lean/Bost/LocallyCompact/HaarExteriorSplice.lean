module

public import Bost.An.Ops.Word

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Gr

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem exterior_splice (m n d : ℕ) (l : ℤ) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l)
    (a F G : Gr ℝ) (f : Gr A) (hF : bar F = (-1:ℤ)^(m+d) • F) :
    (-1:ℤ)^(m*I.card) • ((-1:ℤ)^(n*(I ∪ extra l m).card) •
      (mapHom (algebraMap ℝ A) (flip n (flip m a * F) * G) * f)
        ((I ∪ extra l m) ∪ extra (l+m) n)) =
    (-1:ℤ)^((m+n)*I.card) •
      (mapHom (algebraMap ℝ A) (flip (m+n) a * ((-1:ℤ)^(n*d) • (F*G))) * f)
        (I ∪ extra l (m+n)) := by
  rw [extra_card hI,flip_mul,← flip_add,flip_parity hF,Finset.union_assoc,← extra_union]
  simp only [mul_smul_comm,smul_mul_assoc,map_zsmul,Gr.smul_apply,smul_smul,← pow_add]
  rw [show m*I.card + (n*(I.card+m)+n*(m+d)) = (m+n)*I.card+n*d+(n*m+n*m) by ring,
    pow_add _ _ (n*m+n*m),Even.neg_one_pow ⟨_,rfl⟩,mul_one]
  rw [mul_assoc (flip (m+n) a) F G]

end Bost.LocallyCompact.HaarWords

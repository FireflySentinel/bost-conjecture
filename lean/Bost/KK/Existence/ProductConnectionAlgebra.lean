module

public import Bost.Analytic.KasparovProductCalkin

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem kasparovProductOperator_connection {m n P Q k : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hsum : m+n=1)
    (hMP : Commute m P) (hNQ : Commute n Q) (hK : m*k=0) :
    (kasparovProductOperator m n P Q-Q)*k=0 := by
  have hr := sqrt_mul_eq_zero_of_mul_eq_zero hm hK
  have hnZ : (n-1)*k=0 := by
    rw [← hsum,show n-(m+n)=-m by abel,neg_mul,hK,neg_zero]
  have hs := sqrt_sub_one_mul_eq_zero_of_sub_one_mul_eq_zero hn hnZ
  have hL : Commute (CFC.sqrt m) P := hMP.cfcₙ_nnreal NNReal.sqrt
  have hR : Commute (CFC.sqrt n) Q := hNQ.cfcₙ_nnreal NNReal.sqrt
  unfold kasparovProductOperator
  rw [hL.eq,hR.eq]
  have h : Q*(CFC.sqrt n)-Q=Q*(CFC.sqrt n-1) := by rw [mul_sub,mul_one]
  rw [add_sub_assoc,h,add_mul,mul_assoc,hr,mul_zero,mul_assoc,hs,mul_zero,add_zero]

end Bost.KK.Existence

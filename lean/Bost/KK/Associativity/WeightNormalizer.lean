module

public import Bost.KK.Associativity.CreationIdeal
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic

variable {D X : Type*} [CStarAlgebra D]
    (T : X → D)

theorem normalizer_of_commutes_generators (m : D) (hm : IsSelfAdjoint m) (h : ∀ x, Commute m (T x)) :
    m ∈ (creationRightIdeal T).normalizer := by
  have hM (x : X) : m*T x ∈ (creationRightIdeal T).submodule := by
    rw [(h x).eq]
    exact (creationRightIdeal T).mul_mem_right (mem_creationRightIdeal T x) m
  exact creationRightIdeal_mem_normalizer T hM (by simpa only [hm.star_eq] using hM)

end Bost.KK.Associativity

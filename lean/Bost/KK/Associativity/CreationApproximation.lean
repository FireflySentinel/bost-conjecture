module

public import Bost.KK.Associativity.WeightedCreationPositivity

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra Filter TopologicalSpace
open scoped CStarAlgebra Topology

variable {D X : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem sqrt_gram_norm (t x : D) : ‖CFC.sqrt (star t*t)*x‖=‖t*x‖ := by
  let G := star t*t
  let r := CFC.sqrt G
  have hG : 0 ≤ G := star_mul_self_nonneg _
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg G).isSelfAdjoint
  have hrr : r*r=G := CFC.sqrt_mul_sqrt_self G hG
  have he : star (r*x)*(r*x)=star (t*x)*(t*x) := by
    rw [star_mul,hr.star_eq,star_mul]
    calc
      _ = star x*(r*r)*x := by noncomm_ring
      _ = _ := by rw [hrr]; dsimp only [G]; noncomm_ring
  have h := congrArg norm he
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at h
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp h

end Bost.KK.Associativity

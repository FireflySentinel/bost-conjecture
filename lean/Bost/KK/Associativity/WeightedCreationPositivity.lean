module

public import Bost.KK.Associativity.CreationPositivity

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic CStarAlgebra Filter TopologicalSpace
open scoped CStarAlgebra Topology

variable {D X : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

omit [PartialOrder D] [StarOrderedRing D] in
theorem creationRightIdeal_leftMul_mem (T : X → D) (a : D) {z : D}
    (hz : z ∈ (creationRightIdeal T).submodule) :
    a*z ∈ (creationRightIdeal (fun i => a*T i)).submodule := by
  let J := creationRightIdeal (fun i => a*T i)
  let L := ContinuousLinearMap.mul ℂ D a
  have hSpan : creationSpan T ≤ J.submodule.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,t⟩,rfl⟩
    change a*(T i*t) ∈ J.submodule
    rw [← mul_assoc]
    exact J.mul_mem_right (mem_creationRightIdeal (fun i => a*T i) i) t
  exact closure_minimal hSpan (J.isClosed.preimage L.continuous) hz

theorem sqrt_mul_of_mul_eq_zero (m x : D) (hm : 0 ≤ m) (h : m*x=0) :
    CFC.sqrt m*x=0 := by
  have hr : IsSelfAdjoint (CFC.sqrt m) := (CFC.sqrt_nonneg m).isSelfAdjoint
  have hrr : CFC.sqrt m*CFC.sqrt m=m := CFC.sqrt_mul_sqrt_self m hm
  apply star_mul_self_eq_zero.mp
  rw [star_mul,hr.star_eq]
  calc (star x*CFC.sqrt m)*(CFC.sqrt m*x) = star x*((CFC.sqrt m*CFC.sqrt m)*x) := by noncomm_ring
    _ = 0 := by rw [hrr,h,mul_zero]

end Bost.KK.Associativity

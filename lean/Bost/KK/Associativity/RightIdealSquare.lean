module

public import Bost.KK.Associativity.CreationIdeal
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic CStarAlgebra

variable {D : Type*} [CStarAlgebra D]

theorem mem_rightIdeal_of_mul_star_mem (J : ClosedRightIdeal D) (x : D)
    (hx : x*star x ∈ J.submodule) : x ∈ J.submodule := by
  let N := J.normalizer
  let I := J.normalizerIdeal
  let S : N := ⟨x*star x,⟨J.normalizes_of_mem hx,J.normalizes_of_mem (by simpa only [star_mul,star_star] using hx)⟩⟩
  have hS : S ∈ I.ideal := (J.mem_normalizerIdeal S).mpr
    ⟨hx,by change star (x*star x) ∈ J.submodule; simpa only [star_mul,star_star] using hx⟩
  let : PartialOrder N := CStarAlgebra.spectralOrder _
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing _
  suffices h : x ∈ closure (J.submodule : Set D) by rwa [J.isClosed.closure_eq] at h
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨e,he,heS,he1,heSq⟩ := I.exists_ideal_contraction hS (mul_pos hε hε)
  have hEv : e.val ∈ J.submodule := ((J.mem_normalizerIdeal e).mp he).1
  refine ⟨e.val*x,J.mul_mem_right hEv x,?_⟩
  have heStar : star e.val=e.val := congrArg Subtype.val heS.star_eq
  have hn : ‖1-e.val‖ ≤ 1 := he1
  have hsq : ‖(x*star x)*(1-e.val)‖ < ε*ε := heSq
  let z := (1-e.val)*x
  have hId : z*star z=(1-e.val)*((x*star x)*(1-e.val)) := by
    dsimp only [z]
    rw [star_mul,star_sub,star_one,heStar]
    noncomm_ring
  have hB : ‖z*star z‖ < ε*ε := by
    rw [hId]
    calc
      _ ≤ ‖1-e.val‖*‖(x*star x)*(1-e.val)‖ := norm_mul_le _ _
      _ ≤ 1*‖(x*star x)*(1-e.val)‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ < ε*ε := by simpa using hsq
  have hnorm : ‖z‖*‖z‖ < ε*ε := by
    have h := CStarRing.norm_star_mul_self (x := star z)
    rw [star_star,norm_star] at h
    exact h.symm ▸ hB
  have hz : ‖z‖ < ε := lt_of_not_ge (fun hh => (not_lt_of_ge
    (mul_self_le_mul_self hε.le hh)) hnorm)
  rw [dist_eq_norm]
  simpa only [z,sub_mul,one_mul] using hz

theorem creationRightIdeal_square_eq {X : Type*} (T : X → D) :
    (creationRightIdeal (fun i => T i*star (T i))).submodule=(creationRightIdeal T).submodule := by
  apply le_antisymm
  · apply creationRightIdeal_le
    intro i
    exact (creationRightIdeal T).mul_mem_right (mem_creationRightIdeal T i) _
  · apply creationRightIdeal_le
    intro i
    exact mem_rightIdeal_of_mul_star_mem _ _ (mem_creationRightIdeal (fun i => T i*star (T i)) i)

end Bost.KK.Associativity

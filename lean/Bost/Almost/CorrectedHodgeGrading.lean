module

public import Bost.Almost.CorrectedHodgePairData

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] (S : E≃L[ℂ] E) (Γ : E→L[ℂ] E)
    (hS : Commute S.toContinuousLinearMap Γ)

omit [CompleteSpace E] in
include hS in
theorem correctionInverse_commute_grading : Commute S.symm.toContinuousLinearMap Γ := by
  let A := S.toContinuousLinearMap
  let B := S.symm.toContinuousLinearMap
  have hAB : A*B=1 := ContinuousLinearMap.ext fun x => S.apply_symm_apply x
  have hBA : B*A=1 := ContinuousLinearMap.ext fun x => S.symm_apply_apply x
  calc
    _ = B*Γ*(A*B) := by rw [hAB,mul_one]
    _ = B*(Γ*A)*B := by noncomm_ring
    _ = B*(A*Γ)*B := by rw [← hS.eq]
    _ = (B*A)*Γ*B := by noncomm_ring
    _ = _ := by rw [hBA,one_mul]

include hS in
theorem dualCorrection_commute_grading (hΓ : IsSelfAdjoint Γ) : Commute (dualContinuousEquiv S).toContinuousLinearMap Γ := by
  have h := congrArg star (correctionInverse_commute_grading S Γ hS).eq
  rw [star_mul,star_mul,hΓ.star_eq] at h
  exact h.symm

variable (U : G→* (E→L[ℂ] E)) (hU : ∀ g, Commute (U g) Γ)

omit [CompleteSpace E] in
include hS hU in
theorem transportedLinearRep_commute_grading (g : G) : Commute (transportedLinearRep S U g) Γ := by
  have hh := (hS.mul_left (hU g)).mul_left (correctionInverse_commute_grading S Γ hS)
  exact hh

end Bost.Lafforgue.Dirac

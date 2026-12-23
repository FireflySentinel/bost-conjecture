module

public import Bost.Almost.UnitaryCorrectionCompact
public import Bost.Almost.DiracDualGraphTransport

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : G →* (E →L[ℂ] E))
  (hunit : ∀ g, star (U g⁻¹)=U g) (S : E ≃L[ℂ] E)

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inverseCorrection_commutator (g : G) : S.symm.toContinuousLinearMap*U g-U g*S.symm.toContinuousLinearMap =
    -(S.symm.toContinuousLinearMap*(S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)*S.symm.toContinuousLinearMap) := by
  let A := S.toContinuousLinearMap
  let B := S.symm.toContinuousLinearMap
  have hAB : A*B=1 := ContinuousLinearMap.ext fun x => S.apply_symm_apply x
  have hBA : B*A=1 := ContinuousLinearMap.ext fun x => S.symm_apply_apply x
  change B*U g-U g*B = -(B*(A*U g-U g*A)*B)
  calc
    _ = -(B*A*U g*B-B*U g*(A*B)) := by rw [hAB,hBA,one_mul,mul_one]; abel
    _ = _ := by noncomm_ring

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit in
theorem dualCorrection_commutator (g : G) : (dualContinuousEquiv S).toContinuousLinearMap*U g-U g*(dualContinuousEquiv S).toContinuousLinearMap =
    star (S.symm.toContinuousLinearMap*(S.toContinuousLinearMap*U g⁻¹-U g⁻¹*S.toContinuousLinearMap)*S.symm.toContinuousLinearMap) := by
  rw [← neg_neg (S.symm.toContinuousLinearMap*(S.toContinuousLinearMap*U g⁻¹-U g⁻¹*S.toContinuousLinearMap)*S.symm.toContinuousLinearMap),← inverseCorrection_commutator U S]
  change star S.symm.toContinuousLinearMap*U g-U g*star S.symm.toContinuousLinearMap = _
  rw [star_neg,star_sub,star_mul,star_mul,hunit,neg_sub]

variable (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))

include hunit hSC in
theorem dualCorrection_commutator_continuous : Continuous fun g => (dualContinuousEquiv S).toContinuousLinearMap*U g-U g*(dualContinuousEquiv S).toContinuousLinearMap :=
  ((continuous_const.mul (hSC.comp continuous_inv)).mul continuous_const).star.congr fun g => (dualCorrection_commutator U hunit S g).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit hSK in
theorem dualCorrection_commutator_compact (g : G) : IsCompactOperator ((dualContinuousEquiv S).toContinuousLinearMap*U g-U g*(dualContinuousEquiv S).toContinuousLinearMap) := by
  rw [dualCorrection_commutator U hunit S g]
  exact compact_adjoint_of_compact (isCompactOperator_mul_right (isCompactOperator_mul_left _ (hSK g⁻¹)) _)

end Bost.Lafforgue.Dirac

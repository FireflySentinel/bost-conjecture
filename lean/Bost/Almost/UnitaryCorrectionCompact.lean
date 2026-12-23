module

public import Bost.Almost.CorrectedGraphAction
public import Bost.Almost.CompactActionContinuity

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : G →* (E →L[ℂ] E))
  (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
  (hUb : ∀ g, ‖U g‖ ≤ 1)

def unitaryTranslateDefect (A : E →L[ℂ] E) (g : G) : E →L[ℂ] E := A-U g*A*U g⁻¹

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem unitaryTranslateDefect_commutator (A : E →L[ℂ] E) (g : G) :
    A*U g-U g*A=unitaryTranslateDefect U A g*U g := by
  unfold unitaryTranslateDefect
  rw [sub_mul,mul_assoc _ (U g⁻¹) (U g),← map_mul,inv_mul_cancel,map_one,mul_one]

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem unitaryTranslateDefect_eq_commutator_mul (A : E →L[ℂ] E) (g : G) : unitaryTranslateDefect U A g=(A*U g-U g*A)*U g⁻¹ := by
  unfold unitaryTranslateDefect
  rw [sub_mul,mul_assoc A (U g) (U g⁻¹),← map_mul,mul_inv_cancel,map_one,mul_one]

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem unitaryTranslateDefect_compact_of_commutator (A : E →L[ℂ] E) (g : G) (h : IsCompactOperator (A*U g-U g*A)) :
    IsCompactOperator (unitaryTranslateDefect U A g) := by
  rw [unitaryTranslateDefect_eq_commutator_mul U A]
  exact isCompactOperator_mul_right h _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit in
theorem unitaryTranslateDefect_star (A : E →L[ℂ] E) (g : G) : unitaryTranslateDefect U (star A) g=star (unitaryTranslateDefect U A g) := by
  unfold unitaryTranslateDefect
  rw [star_sub,star_mul,star_mul,hunit,show star (U g)=U g⁻¹ from by simpa only [inv_inv] using hunit g⁻¹,mul_assoc]

include hunit hstrong in
theorem unitary_action_star_strong (x : E) : Continuous fun g => star (U g) x := by
  refine ((hstrong x).comp continuous_inv).congr fun g => ?_
  change U g⁻¹ x=star (U g) x
  rw [← hunit g,star_star]

variable (A : E →L[ℂ] E) (hK : ∀ g, IsCompactOperator (unitaryTranslateDefect U A g))
    (hC : Continuous (unitaryTranslateDefect U A))

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
include hK in
theorem unitaryCommutator_compact (g : G) : IsCompactOperator (A*U g-U g*A) := by
  rw [unitaryTranslateDefect_commutator U A]
  exact isCompactOperator_mul_right (hK g) _

include hunit hstrong hUb hK hC in
theorem unitaryCommutator_continuous : Continuous fun g => A*U g-U g*A :=
  (compactFamily_mul_strongStar_continuous (unitaryTranslateDefect U A) U hC hK 1 hUb (unitary_action_star_strong U hunit hstrong)).congr
    fun g => (unitaryTranslateDefect_commutator U A g).symm

variable (S : E ≃L[ℂ] E)

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugatedAction_sub_eq (g : G) : transportedLinearRep S U g-U g = (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)*S.symm.toContinuousLinearMap := by
  have he : S.toContinuousLinearMap*S.symm.toContinuousLinearMap=1 := ContinuousLinearMap.ext fun x => S.apply_symm_apply x
  have hf : transportedLinearRep S U g=S.toContinuousLinearMap*U g*S.symm.toContinuousLinearMap := ContinuousLinearMap.ext fun x => rfl
  rw [hf,sub_mul,mul_assoc (U g),he,mul_one]

variable (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
include hSK in
theorem conjugatedAction_sub_compact (g : G) : IsCompactOperator (transportedLinearRep S U g-U g) := by
  rw [conjugatedAction_sub_eq U S]
  exact isCompactOperator_mul_right (hSK g) _

omit [IsTopologicalGroup G] in
include hSC in
theorem conjugatedAction_sub_continuous : Continuous fun g => transportedLinearRep S U g-U g :=
  (hSC.mul continuous_const).congr fun g => (conjugatedAction_sub_eq U S g).symm

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.CorrectedHodgeData
public import Bost.Almost.DiracHodgeDual
public import Bost.Almost.UnitaryDualCorrection

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : G →* (E →L[ℂ] E))
    (hunit : ∀ g, star (U g⁻¹)=U g)
    (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit in
theorem dualAction_compat (g : G) : star (transportedLinearRep (dualContinuousEquiv S) U g)*transportedLinearRep S U g=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let SL := dualContinuousEquiv S
  change ⟪y,star (transportedLinearRep SL U g) (transportedLinearRep S U g x)⟫_ℂ=⟪y,x⟫_ℂ
  rw [star_eq_adjoint,adjoint_inner_right,transportedLinearRep_apply,transportedLinearRep_apply]
  have hinner (x' y' : E) : ⟪SL x',S y'⟫_ℂ=⟪x',y'⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) (dualContinuousEquiv_inner S y' x')
    simpa only [inner_conj_symm] using h
  rw [hinner,← adjoint_inner_right,← star_eq_adjoint,show star (U g)=U g⁻¹ from by simpa only [inv_inv] using hunit g⁻¹,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,_root_.one_apply_eq_self]
  have hx := hinner (SL.symm y) (S.symm x)
  rw [SL.apply_symm_apply,S.apply_symm_apply] at hx
  exact hx.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit in
theorem adjointCorrection_commutator (g : G) : star B*U g-U g*star B = -star (B*U g⁻¹-U g⁻¹*B) := by
  rw [star_sub,star_mul,star_mul,hunit,neg_sub]

variable (hBK : ∀ g, IsCompactOperator (B*U g-U g*B))
    (hBC : Continuous fun g => B*U g-U g*B)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hunit hBK in
theorem adjointCorrection_commutator_compact (g : G) : IsCompactOperator (star B*U g-U g*star B) := by
  rw [adjointCorrection_commutator U hunit B]
  exact (compact_adjoint_of_compact (hBK g⁻¹)).neg

include hunit hBC in
theorem adjointCorrection_commutator_continuous : Continuous fun g => star B*U g-U g*star B :=
  ((hBC.comp continuous_inv).star.neg).congr fun g => (adjointCorrection_commutator U hunit B g).symm

end Bost.Lafforgue.Dirac

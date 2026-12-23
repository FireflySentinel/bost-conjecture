module

public import Bost.Almost.CorrectedHodgePairHomotopy

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped InnerProductSpace unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d e : E→ₗ.[ℂ] E} (S : E≃L[ℂ] E) (B : E→L[ℂ] E)
  (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
  (hd₀ : Dense (d.domain : Set E))
  (hc : e.IsClosed) (hd : Dense (e.domain : Set E))
  (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
  (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖<1)

def correctedGraphRightEquiv : E≃L[ℂ] d.graph :=
  (hodgeGraphEquiv hc hd hsq hT hgap).trans (correctedGraphIso S B h).symm

def correctedGraphLeftEquiv : E≃L[ℂ] d†.graph :=
  (hodgeGraphEquiv (adjointDifferentialClosed hd) (adjoint_dense hc hd) (adjoint_sq hd hsq)
    (dualDiracSelfAdjoint hc hd hT) (dualDiracGap hc hd hT hgap)).trans
      (correctedAdjointGraphIso S B h hd₀ hd).symm

local notation "R" => correctedGraphRightEquiv S B h hc hd hsq hT hgap
local notation "L" => correctedGraphLeftEquiv S B h hd₀ hc hd hsq hT hgap
local notation "PR" => hodgeGraphWeight hc hT
local notation "PL" => hodgeGraphWeight (adjointDifferentialClosed hd) (dualDiracSelfAdjoint hc hd hT)

theorem correctedGraphRightEquiv_first (x : E) : (R x).val.1=S.symm (PR x) := rfl

theorem correctedGraphLeftEquiv_first (x : E) : (L x).val.1=(dualContinuousEquiv S).symm (PL x) := rfl

theorem correctedGraph_pairing (x y : E) : ⟪(L x).val.1,(R y).val.1⟫_ℂ=⟪PL x,PR y⟫_ℂ := by
  rw [correctedGraphLeftEquiv_first,correctedGraphRightEquiv_first]
  have hh := dualContinuousEquiv_inner S (S.symm (PR y)) ((dualContinuousEquiv S).symm (PL x))
  rw [S.apply_symm_apply,(dualContinuousEquiv S).apply_symm_apply] at hh
  have hc' := congrArg (starRingEnd ℂ) hh
  rw [inner_conj_symm,inner_conj_symm] at hc'
  exact hc'.symm

variable (Γ : E→L[ℂ] E) (hΓ : IsSelfAdjoint Γ)
    (hΓd : ∀ x y : E, (x,y) ∈ d.graph → (Γ x,-Γ y) ∈ d.graph)
    (hΓe : ∀ x y : E, (x,y) ∈ e.graph → (Γ x,-Γ y) ∈ e.graph)
    (hΓS : Commute S.toContinuousLinearMap Γ)

include hΓ hΓd hΓe hΓS in
theorem correctedGraphRightEquiv_grade (x : E) :
    (R (Γ x)).val=(Γ (R x).val.1,-Γ (R x).val.2) := by
  have hA := addAdjoint_anticommute hd Γ hΓ hΓe
  have hC := hodgeGraphWeight_commute_grading hc Γ hΓ (pker_preserved_anticommute Γ hΓe) hT hA
  have hS := correctionInverse_commute_grading S Γ hΓS
  have hf : (R (Γ x)).val.1=Γ (R x).val.1 := by
    rw [correctedGraphRightEquiv_first,correctedGraphRightEquiv_first]
    rw [show PR (Γ x)=Γ (PR x) from congrArg (fun T : E→L[ℂ] E => T x) hC.eq]
    exact congrArg (fun T : E→L[ℂ] E => T (PR x)) hS.eq
  have ha : tot d (R (Γ x)).val.1=(R (Γ x)).val.2 := tot_eq_of_graph (R (Γ x)).property
  have hb : tot d (Γ (R x).val.1)= -Γ (R x).val.2 := tot_eq_of_graph (hΓd _ _ (R x).property)
  rw [hf] at ha
  exact Prod.ext hf (ha.symm.trans hb)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : G→* (E→L[ℂ] E))
  (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)
  (hUb : ∀ g, ‖U g‖ ≤ 1)
  (hBK : ∀ g, IsCompactOperator (B*U g-U g*B)) (hBC : Continuous fun g => B*U g-U g*B)
  (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
  (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))
  (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
  (hFK : ∀ g, IsCompactOperator (phase hT*U g-U g*phase hT))
  (hFC : Continuous fun g => phase hT*U g-U g*phase hT)

local notation "DR" => correctedRightHodgeData S B h U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
local notation "DL" => correctedLeftHodgeData S B h hd₀ U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
local notation "Gd" => diagonalGraphLinearRep U hU

omit [IsTopologicalGroup G] in
theorem correctedGraphRightEquiv_group (g : G) (x : E) : R ((DR).graphAction g x)=Gd g (R x) := by
  change (correctedGraphIso S B h).symm (hodgeGraphEquiv hc hd hsq hT hgap
    (hodgeNormalizedAction hc hd hsq hT hgap (transportedLinearRep (correctedGraphIso S B h) Gd) g x))=_
  rw [hodgeNormalizedAction_apply,(hodgeGraphEquiv hc hd hsq hT hgap).apply_symm_apply,
    transportedLinearRep_apply,(correctedGraphIso S B h).symm_apply_apply]
  rfl

local notation "c" => (hilbertPairWeightBound (NormalizedGraphData.K DL+NormalizedGraphData.W DL*(1-NormalizedGraphData.K DL)) (NormalizedGraphData.K DR+NormalizedGraphData.W DR*(1-NormalizedGraphData.K DR)))⁻¹

theorem correctedGraph_normalizedPairing (x : Conj E) (y : E) :
    normalizedPairing DL DR 0 x y=c • ⟪(L (Conj.ofConj x)).val.1,(R y).val.1⟫_ℂ := by
  rw [normalizedPairing_formula,correctedGraph_pairing]
  have hw (T : E→L[ℂ] E) : graphWeightInterp T 0=T := by unfold graphWeightInterp; simp
  simp only [hw]
  rfl

end Bost.Lafforgue.Dirac

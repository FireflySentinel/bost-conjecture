module

public import Bost.Almost.HodgeNormalizedData
public import Bost.Almost.DiracGraphGroup
public import Bost.Almost.UnitaryCorrectionCompact

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d e : E →ₗ.[ℂ] E} (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
    (U : G →* (E →L[ℂ] E)) (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)
    (hUb : ∀ g, ‖U g‖ ≤ 1)

local notation "Ug" => diagonalGraphLinearRep U hU
local notation "v" => correctedGraphIso S B h
local notation "U'" => transportedLinearRep S U
local notation "V'" => transportedLinearRep v Ug

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
include hUb in
theorem diagonalGraphLinearRep_norm (g : G) : ‖Ug g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(U g x.val.1,U g x.val.2)‖ ≤ 1*‖x.val‖
  rw [one_mul,Prod.norm_def,Prod.norm_def,max_le_iff]
  have h₁ := ((U g).le_opNorm x.val.1).trans (mul_le_of_le_one_left (norm_nonneg _) (hUb g))
  have h₂ := ((U g).le_opNorm x.val.2).trans (mul_le_of_le_one_left (norm_nonneg _) (hUb g))
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _)⟩

variable (hBK : ∀ g, IsCompactOperator (B*U g-U g*B))
    (hBC : Continuous fun g => B*U g-U g*B)

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
include hBK in
theorem correctedSecondDefect_compact (g : G) : IsCompactOperator (graphSecondDefect V' U' g) := by
  rw [correctedGraphAction_secondOp S B h U Ug (diagonalGraphLinearRep_apply U hU)]
  exact ((hBK g).comp_clm _).clm_comp _

omit [CompleteSpace E] [IsTopologicalGroup G] in
include hBC in
theorem correctedSecondDefect_continuous : Continuous (graphSecondDefect V' U') := by
  have he : Continuous fun g => S.toContinuousLinearMap.comp ((B*U g-U g*B).comp (S.symm.toContinuousLinearMap.comp ((fst ℂ E E).comp e.graph.subtypeL))) :=
    continuous_const.clm_comp (hBC.clm_comp continuous_const)
  exact he.congr fun g => (correctedGraphAction_secondOp S B h U Ug (diagonalGraphLinearRep_apply U hU) g).symm

variable (hc : e.IsClosed) (hd : Dense (e.domain : Set E))
    (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
    (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))
    (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hFK : ∀ g, IsCompactOperator (phase hT*U g-U g*phase hT))
    (hFC : Continuous fun g => phase hT*U g-U g*phase hT)

include hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC in
def correctedHodgeData : NormalizedGraphData (E:=E) (G:=G) :=
  mkHodgeNormalizedData hc hd hsq hT hgap U U' V'
    (correctedGraphAction_first S B h U Ug (diagonalGraphLinearRep_apply U hU)) hunit hstrong
    (conjugatedAction_sub_compact U S hSK) (conjugatedAction_sub_continuous U S hSC) hFK hFC
    (correctedSecondDefect_compact S B h U hU hBK) (correctedSecondDefect_continuous S B h U hU hBC)
    (max ‖renormConjugation S‖ ‖renormConjugation v‖) (norm_nonneg _ |>.trans (le_max_left _ _))
    (fun g => ((renormConjugation S).le_opNorm (U g)).trans ((mul_le_of_le_one_right (norm_nonneg _) (hUb g)).trans (le_max_left _ _)))
    (fun g => ((renormConjugation v).le_opNorm (Ug g)).trans ((mul_le_of_le_one_right (norm_nonneg _) (diagonalGraphLinearRep_norm U hU hUb g)).trans (le_max_right _ _)))

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.GraphHilbertChartDefs
public import Bost.Almost.GraphHilbertCharts
public import Bost.Almost.GraphHilbertChartDifferential
public import Bost.Almost.GraphHilbertSimilarity
public import Bost.Almost.GraphCycleTransport
public import Bost.Almost.HilbertLeftGraph
public import Bost.Almost.DeRhamFieldGrade

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d e : E→ₗ.[ℂ] E} (S : E≃L[ℂ] E) (B : E→L[ℂ] E)
  (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
  (hd₀ : Dense (d.domain : Set E))
  (hc : e.IsClosed) (hd : Dense (e.domain : Set E))
  (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
  (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖<1)

local notation "R" => correctedGraphRightEquiv S B h hc hd hsq hT hgap
local notation "L" => correctedGraphLeftEquiv S B h hd₀ hc hd hsq hT hgap
local notation "PR" => hodgeGraphWeight hc hT
local notation "PL" => hodgeGraphWeight (adjointDifferentialClosed hd) (dualDiracSelfAdjoint hc hd hT)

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
local notation "c" => (hilbertPairWeightBound (NormalizedGraphData.K DL+NormalizedGraphData.W DL*(1-NormalizedGraphData.K DL)) (NormalizedGraphData.K DR+NormalizedGraphData.W DR*(1-NormalizedGraphData.K DR)))⁻¹

theorem correctedGraphLeftEquiv_smul_fst (a : ℂ) (w : E) : (L (a • w)).val.1=a • (L w).val.1 := by
  rw [_root_.map_smul]
  rfl

end Bost.Lafforgue.Dirac


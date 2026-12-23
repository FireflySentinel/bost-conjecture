module

public import Bost.Almost.HodgeNormalizedGraph
public import Bost.Almost.CompactActionContinuity

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap Topology

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†)) (hgap : ‖res hT-kernelProjection hT‖ < 1)

local notation "e" => hodgeGraphEquiv hc hd hsq hT hgap
local notation "φ" => phase hT

variable (U0 U : G →* (E →L[ℂ] E)) (Ug : G →* (d.graph →L[ℂ] d.graph))
    (hU : ∀ g (x : d.graph), (Ug g x).val.1=U g x.val.1)
    (hunit : ∀ g, star (U0 g⁻¹)=U0 g) (hstrong : ∀ x, Continuous fun g => U0 g x)
    (hAK : ∀ g, IsCompactOperator (U g-U0 g)) (hAC : Continuous fun g => U g-U0 g)
    (hFK : ∀ g, IsCompactOperator (φ*U0 g-U0 g*φ)) (hFC : Continuous fun g => φ*U0 g-U0 g*φ)
    (hDK : ∀ g, IsCompactOperator (graphSecondDefect Ug U g)) (hDC : Continuous fun g => graphSecondDefect Ug U g)
    (C : ℝ) (hC : 0 ≤ C) (hUb : ∀ g, ‖U g‖ ≤ C) (hUgb : ∀ g, ‖Ug g‖ ≤ C)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hd hsq hDK in
theorem hodgeNormalizedDerivative_compact (g : G) : IsCompactOperator (normalizedGraphDerivativeDefect (differentialKernelProjection hc) φ U (hodgeNormalizedAction hc hd hsq hT hgap Ug) g) := by
  rw [hodgeNormalizedAction_derivative hc hd hsq hT hgap Ug U]
  exact (hDK g).comp_clm (e).toContinuousLinearMap

omit [IsTopologicalGroup G] in
include hd hsq hDC in
theorem hodgeNormalizedDerivative_continuous : Continuous (normalizedGraphDerivativeDefect (differentialKernelProjection hc) φ U (hodgeNormalizedAction hc hd hsq hT hgap Ug)) := by
  have h : Continuous fun g => (graphSecondDefect Ug U g).comp (e).toContinuousLinearMap := hDC.clm_comp (continuous_const (y := (e).toContinuousLinearMap))
  exact h.congr fun g => (hodgeNormalizedAction_derivative hc hd hsq hT hgap Ug U g).symm

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Dirac

noncomputable def mkHodgeNormalizedData {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†)) (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (U0 U : G →* (E →L[ℂ] E)) (Ug : G →* (d.graph →L[ℂ] d.graph))
    (hU : ∀ g (x : d.graph), (Ug g x).val.1=U g x.val.1)
    (hunit : ∀ g, star (U0 g⁻¹)=U0 g) (hstrong : ∀ x, Continuous fun g => U0 g x)
    (hAK : ∀ g, IsCompactOperator (U g-U0 g)) (hAC : Continuous fun g => U g-U0 g)
    (hFK : ∀ g, IsCompactOperator (phase hT*U0 g-U0 g*phase hT)) (hFC : Continuous fun g => phase hT*U0 g-U0 g*phase hT)
    (hDK : ∀ g, IsCompactOperator (graphSecondDefect Ug U g)) (hDC : Continuous fun g => graphSecondDefect Ug U g)
    (M : ℝ) (hM : 0 ≤ M) (hUb : ∀ g, ‖U g‖ ≤ M) (hUgb : ∀ g, ‖Ug g‖ ≤ M) :
    NormalizedGraphData (E:=E) (G:=G) := by
  let v := hodgeGraphEquiv hc hd hsq hT hgap
  refine ⟨differentialKernelProjection hc,phase hT,phaseGraphWeight hT,?_,?_,?_,?_,?_,?_,U0,U,
    hodgeNormalizedAction hc hd hsq hT hgap Ug,?_,hunit,hstrong,hAK,hAC,hFK,hFC,?_,?_,
    max M (‖renormConjugation v.symm‖*M),?_,?_,?_⟩
  · exact differentialKernelProjection_sq hc
  · exact differentialKernelProjection_selfAdjoint hc
  · exact phaseGraphWeight_commute_differentialKernel hc hsq hd hT
  · exact phase_square_mul_differentialComplement hc hd hsq hT hgap
  · exact hodgeGraphWeight_nonneg hc hd hsq hT
  · exact hodgeGraphWeight_injective hc hd hsq hT hgap
  · exact hodgeNormalizedAction_weight hc hd hsq hT hgap Ug U hU
  · exact hodgeNormalizedDerivative_compact hc hd hsq hT hgap U Ug hDK
  · exact hodgeNormalizedDerivative_continuous hc hd hsq hT hgap U Ug hDC
  · exact hM.trans (le_max_left _ _)
  · exact fun g => (hUb g).trans (le_max_left _ _)
  · intro g
    exact ((renormConjugation v.symm).le_opNorm (Ug g)).trans
      ((mul_le_mul_of_nonneg_left (hUgb g) (norm_nonneg _)).trans (le_max_right _ _))

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.CorrectedHodgeDualData
public import Bost.Almost.HodgePairWeights
public import Bost.Almost.NormalizedGraphGrading

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d e : E →ₗ.[ℂ] E} (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
    (hd₀ : Dense (d.domain : Set E)) (hc₀ : d.IsClosed)
    (U : G →* (E →L[ℂ] E)) (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)
    (hUb : ∀ g, ‖U g‖ ≤ 1)
    (hBK : ∀ g, IsCompactOperator (B*U g-U g*B)) (hBC : Continuous fun g => B*U g-U g*B)
    (hc : e.IsClosed) (hd : Dense (e.domain : Set E))
    (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
    (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))
    (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hFK : ∀ g, IsCompactOperator (phase hT*U g-U g*phase hT))
    (hFC : Continuous fun g => phase hT*U g-U g*phase hT)

local notation "F" => phase hT

def correctedRightHodgeData : NormalizedGraphData (E:=E) (G:=G) :=
  correctedHodgeData S B h U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC

include hc hd hT in
theorem dualDiracSelfAdjoint : IsSelfAdjoint (e†+(e†)†) := (dualDirac_eq hc hd).symm ▸ hT

theorem phase_eq_of_dirac_eq {T T' : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T) (h₂ : IsSelfAdjoint T') (he : T=T') : phase h₁=phase h₂ := by
  subst T'
  rfl

theorem gap_eq_of_dirac_eq {T T' : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T) (h₂ : IsSelfAdjoint T') (he : T=T') :
    ‖res h₁-kernelProjection h₁‖=‖res h₂-kernelProjection h₂‖ := by
  subst T'
  rfl

theorem dualDiracPhase_eq : phase (dualDiracSelfAdjoint hc hd hT)=phase hT := phase_eq_of_dirac_eq _ _ (dualDirac_eq hc hd)

include hgap in
theorem dualDiracGap : ‖res (dualDiracSelfAdjoint hc hd hT)-kernelProjection (dualDiracSelfAdjoint hc hd hT)‖ < 1 := by
  rw [gap_eq_of_dirac_eq (dualDiracSelfAdjoint hc hd hT) hT (dualDirac_eq hc hd)]
  exact hgap

def correctedLeftHodgeData : NormalizedGraphData (E:=E) (G:=G) :=
  correctedHodgeData (dualContinuousEquiv S) (star B) (correctedAdjointGraph_mem S B h hd₀ hd)
    U (adjointGraph_group_mem U hU hd₀ hunit) hUb
    (adjointCorrection_commutator_compact U hunit B hBK) (adjointCorrection_commutator_continuous U hunit B hBC)
    (adjointDifferentialClosed hd) (adjoint_dense hc hd) (adjoint_sq hd hsq)
    (dualDiracSelfAdjoint hc hd hT) (dualDiracGap hc hd hT hgap) hunit hstrong
    (dualCorrection_commutator_compact U hunit S hSK) (dualCorrection_commutator_continuous U hunit S hSC)
    (fun g => (dualDiracPhase_eq hc hd hT).symm ▸ hFK g) ((dualDiracPhase_eq hc hd hT).symm ▸ hFC)

end Bost.Lafforgue.Dirac

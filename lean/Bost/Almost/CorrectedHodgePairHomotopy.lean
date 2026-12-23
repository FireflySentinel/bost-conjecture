module

public import Bost.Almost.CorrectedHodgeGrading
public import Bost.Almost.HodgeKernelAnticommute
public import Bost.Almost.GraphHodgeCycleData
public import Bost.Almost.HodgeContractionAlgebra

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap Bost.Analytic
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)

theorem correctedHodgePairCycleData {d e : E →ₗ.[ℂ] E} (S : E≃L[ℂ] E) (B : E→L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
    (hd₀ : Dense (d.domain : Set E))
    (U : G→* (E→L[ℂ] E)) (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)
    (hUb : ∀ g, ‖U g‖ ≤ 1)
    (hBK : ∀ g, IsCompactOperator (B*U g-U g*B)) (hBC : Continuous fun g => B*U g-U g*B)
    (hc : e.IsClosed) (hd : Dense (e.domain : Set E)) (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
    (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖<1)
    (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))
    (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hFK : ∀ g, IsCompactOperator (phase hT*U g-U g*phase hT))
    (hFC : Continuous fun g => phase hT*U g-U g*phase hT)
    (Γ : E→L[ℂ] E) (hΓ : IsSelfAdjoint Γ) (hΓsq : Γ*Γ=1)
    (hΓd : ∀ x y : E, (x,y) ∈ e.graph → (Γ x,-Γ y) ∈ e.graph)
    (hΓU : ∀ g, Commute (U g) Γ) (hΓS : Commute S.toContinuousLinearMap Γ)
    (hFcompact : IsCompactOperator (↑(phase hT*phase hT-1) : E→E))

    : let DR := correctedRightHodgeData S B h U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
      let DL := correctedLeftHodgeData S B h hd₀ U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
      GraphHodgeCycleData DL DR Γ := by
  let DR := correctedRightHodgeData S B h U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
  let DL := correctedLeftHodgeData S B h hd₀ U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC
  let hTL := dualDiracSelfAdjoint hc hd hT
  let K := differentialKernelProjection hc
  let K' := differentialKernelProjection (adjointDifferentialClosed hd)
  let W := phaseGraphWeight hT
  let PL := K'+W*(1-K')
  let PR := K+W*(1-K)
  have hW : DL.W=W := by
    change phaseGraphWeight hTL=W
    simp only [W,dualDirac_eq hc hd]
  have hFL : DL.F=phase hT := dualDiracPhase_eq hc hd hT
  have hPL : DL.K+DL.W*(1-DL.K)=PL := by rw [hW]; rfl
  have hPR : DR.K+DR.W*(1-DR.K)=PR := rfl
  have hA := addAdjoint_anticommute hd Γ hΓ hΓd
  have hΓK := pker_preserved_anticommute Γ hΓd
  have hΓK' := pker_preserved_anticommute Γ (fun x y hx => adjointGraph_anticommute hd Γ hΓ hΓd hx)
  have hWΓ := phaseGraphWeight_commute_grading hT Γ hA hΓ
  have hLΓ : Commute PL Γ := (differentialKernelProjection_commute_grading (adjointDifferentialClosed hd) Γ hΓ hΓK').add_left
     (hWΓ.mul_left ((Commute.one_left Γ).sub_left (differentialKernelProjection_commute_grading (adjointDifferentialClosed hd) Γ hΓ hΓK')))
  have hRΓ : Commute PR Γ := hodgeGraphWeight_commute_grading hc Γ hΓ hΓK hT hA
  have hUL : ∀ g, Commute (DL.ambientAction g) Γ := transportedLinearRep_commute_grading (dualContinuousEquiv S) Γ (dualCorrection_commute_grading S Γ hΓS hΓ) U hΓU
  have hUR : ∀ g, Commute (DR.ambientAction g) Γ := transportedLinearRep_commute_grading S Γ hΓS U hΓU
  have hPLΓ : Commute (DL.K+DL.W*(1-DL.K)) Γ := hPL.symm ▸ hLΓ
  have hPRΓ : Commute (DR.K+DR.W*(1-DR.K)) Γ := hPR.symm ▸ hRΓ
  have hPComm : Commute (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) := by
    rw [hPL,hPR]
    exact hodgeGraphWeights_commute hc hd hsq hT
  have hQΓ (t : I) : star Γ*hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t =
      hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t*Γ := by
    rw [hΓ.star_eq,hPL,hPR]
    exact (hodgePairWeight_norm_commute hc hd hsq hT Γ (hodgePairWeight_commute_grading hT Γ hA hΓ) t).eq.symm
  have hQF (t : I) : star DL.F*hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t =
      hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t*DR.F := by
    rw [hFL,(phase_isSelfAdjoint hT).star_eq,hPL,hPR]
    change phase hT*hilbertPairWeight PL PR t=hilbertPairWeight PL PR t*phase hT
    exact (hodgePairWeight_norm_commute hc hd hsq hT _ (hodgePairWeight_commute_phase hT) t).eq.symm
  have hoddL : DL.F*Γ= -(Γ*DL.F) := hFL.symm ▸ phase_anticommute hT Γ hA hΓ
  have hoddR : Γ*DR.F= -(DR.F*Γ) := by
    change Γ*phase hT=-(phase hT*Γ)
    rw [phase_anticommute hT Γ hA hΓ,neg_neg]

  have hDiff : star DL.differential * hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0 =
      hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0 * DR.differential := by
    rw [hPL,hPR]
    change star (DL.F*(1-K'))*hilbertPairWeight PL PR 0 =
      hilbertPairWeight PL PR 0*(phase hT*(1-K))
    rw [hFL]
    exact hodgeDifferential_pair hc hd hsq hT 0
  have hKLΓ : Commute DL.K Γ :=
    differentialKernelProjection_commute_grading (adjointDifferentialClosed hd) Γ hΓ hΓK'
  have hKRΓ : Commute DR.K Γ :=
    differentialKernelProjection_commute_grading hc Γ hΓ hΓK
  have hdLodd : DL.differential*Γ= -(Γ*DL.differential) := by
    unfold NormalizedGraphData.differential
    calc
      _ = DL.F*((1-DL.K)*Γ) := mul_assoc _ _ _
      _ = DL.F*(Γ*(1-DL.K)) := by rw [((Commute.one_left Γ).sub_left hKLΓ).eq]
      _ = (DL.F*Γ)*(1-DL.K) := (mul_assoc _ _ _).symm
      _ = _ := by rw [hoddL,neg_mul,mul_assoc]
  have hdRodd : Γ*DR.differential= -(DR.differential*Γ) := by
    unfold NormalizedGraphData.differential
    calc
      _ = (Γ*DR.F)*(1-DR.K) := (mul_assoc _ _ _).symm
      _ = -(DR.F*Γ*(1-DR.K)) := by rw [hoddR,neg_mul]
      _ = -(DR.F*(Γ*(1-DR.K))) := by rw [mul_assoc]
      _ = -(DR.F*((1-DR.K)*Γ)) := by rw [← ((Commute.one_left Γ).sub_left hKRΓ).eq]
      _ = _ := by rw [mul_assoc]
  exact
    { grading_pair := hQΓ
      grading_sq := hΓsq
      left_grade_action := normalizedInterpOp_grading_translate DL Γ hPLΓ hUL
      right_grade_action := normalizedInterpOp_grading_translate DR Γ hPRΓ hUR
      left_phase_odd := hoddL
      right_phase_odd := hoddR
      commute_weight := hPComm
      phase_pair := hQF
      left_phase_sq := hFL.symm ▸ hFcompact
      right_phase_sq := hFcompact
      differential_pair := hDiff
      left_diff_odd := hdLodd
      right_diff_odd := hdRodd
      left_diff_sq := hodgeGraphDifferential_sq (adjointDifferentialClosed hd) (adjoint_dense hc hd) (adjoint_sq hd hsq) hTL
      right_diff_sq := hodgeGraphDifferential_sq hc hd hsq hT
      left_contraction_sq := hodgeGraphContraction_sq (adjointDifferentialClosed hd) (adjoint_dense hc hd) (adjoint_sq hd hsq) hTL
      right_contraction_sq := hodgeGraphContraction_sq hc hd hsq hT }

def correctedHodgePairHomotopy {d e : E →ₗ.[ℂ] E} (S : E≃L[ℂ] E) (B : E→L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
    (hd₀ : Dense (d.domain : Set E))
    (U : G→* (E→L[ℂ] E)) (hU : ∀ g x y, (x,y) ∈ d.graph → (U g x,U g y) ∈ d.graph)
    (hUb : ∀ g, ‖U g‖ ≤ 1)
    (hBK : ∀ g, IsCompactOperator (B*U g-U g*B)) (hBC : Continuous fun g => B*U g-U g*B)
    (hc : e.IsClosed) (hd : Dense (e.domain : Set E)) (hsq : ∀ x : e.domain, ∃ h : e x ∈ e.domain, e ⟨e x,h⟩=0)
    (hT : IsSelfAdjoint (e+e†)) (hgap : ‖res hT-kernelProjection hT‖<1)
    (hunit : ∀ g, star (U g⁻¹)=U g) (hstrong : ∀ x, Continuous fun g => U g x)
    (hSK : ∀ g, IsCompactOperator (S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap))
    (hSC : Continuous fun g => S.toContinuousLinearMap*U g-U g*S.toContinuousLinearMap)
    (hFK : ∀ g, IsCompactOperator (phase hT*U g-U g*phase hT))
    (hFC : Continuous fun g => phase hT*U g-U g*phase hT)
    (Γ : E→L[ℂ] E) (hΓ : IsSelfAdjoint Γ) (hΓsq : Γ*Γ=1)
    (hΓd : ∀ x y : E, (x,y) ∈ e.graph → (Γ x,-Γ y) ∈ e.graph)
    (hΓU : ∀ g, Commute (U g) Γ) (hΓS : Commute S.toContinuousLinearMap Γ)
    (hFcompact : IsCompactOperator (↑(phase hT*phase hT-1) : E→E))
    (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r}) :
    Σ c₀ : BanachCycle α α len, Σ c₁ : BanachCycle α α len, BanachHomotopy c₀ c₁ := by
  let H := correctedHodgePairCycleData S B h hd₀ U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC Γ hΓ hΓsq hΓd hΓU hΓS hFcompact
  let hD : ∀ g, star ((correctedLeftHodgeData S B h hd₀ U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC).ambientAction g) *
    (correctedRightHodgeData S B h U hU hUb hBK hBC hc hd hsq hT hgap hunit hstrong hSK hSC hFK hFC).ambientAction g=1 :=
    dualAction_compat U hunit S
  exact ⟨H.fiber len hproper hD 0,H.fiber len hproper hD 1,H.homotopy len hproper hD⟩

end Bost.Lafforgue.Dirac

module

public import Bost.Almost.NormalizedPairPhaseCycle

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (DL DR : NormalizedGraphData (E:=E) (G:=G))
    (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g ≤ r})
    (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

local notation "P" => normalizedInterpolationPair DL DR len hproper hD
local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "Q" t => hilbertPairWeight PL PR t
local notation "A" => InterpolationPair.covariance P
local notation "op" => normalizedFiberOperator DL DR len hproper hD
local notation "sec" => normalizedSectionOperator DL DR len hproper hD

variable (ΓL ΓR : E →L[ℂ] E)

theorem normalizedGrading_square (hL : ΓL*ΓL=1) (hR : ΓR*ΓR=1) (t : I) :
    composeOperator (op ΓL ΓR t) (op ΓL ΓR t)=operatorId ((P).fieldPair.fiberPair t) := by
  rw [normalizedFiberOperator_comp,hL,hR,normalizedFiberOperator_one]

theorem normalizedGrading_odd (hL : DL.F*ΓL= -(ΓL*DL.F)) (hR : ΓR*DR.F= -(DR.F*ΓR)) (t : I) :
    composeOperator (op ΓL ΓR t) (op DL.F DR.F t)= -composeOperator (op DL.F DR.F t) (op ΓL ΓR t) := by
  rw [normalizedFiberOperator_comp,normalizedFiberOperator_comp,normalizedFiberOperator_neg,hL,hR]

theorem normalizedGrading_equivariant
    (hL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR) (g : G) (t : I) :
    ((A).fiberGroup (P).fieldPair t).translate g (op ΓL ΓR t)=op ΓL ΓR t := by
  rw [normalizedFiberOperator_translate,hL,hR]


theorem normalizedPhase_square_defect (t : I) :
    composeOperator (op DL.F DR.F t) (op DL.F DR.F t)-operatorId ((P).fieldPair.fiberPair t) = op (DL.F*DL.F-1) (DR.F*DR.F-1) t := by
  rw [normalizedFiberOperator_comp,← normalizedFiberOperator_one DL DR len hproper hD t,normalizedFiberOperator_sub]

omit [IsTopologicalGroup G] in
theorem normalizedPhase_square_compatible (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F) (t : I) : star (DL.F*DL.F-1)*(Q t)=(Q t)*(DR.F*DR.F-1) := by
  let q := Q t
  have h := hF t
  change star DL.F*q=q*DR.F at h
  change star (DL.F*DL.F-1)*q=q*(DR.F*DR.F-1)
  rw [star_sub,star_mul,star_one,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,h,← mul_assoc,h,mul_assoc]

theorem normalizedPhase_fiber_square_compact (hW : Commute PL PR) (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E)) (t : I) :
    composeOperator (op DL.F DR.F t) (op DL.F DR.F t)-operatorId ((P).fieldPair.fiberPair t) ∈ ((P).fieldPair.fiberPair t).compactOperators := by
  rw [normalizedPhase_square_defect]
  exact normalizedFiberOperator_compact DL DR len hproper hD _ _ t hW hKL hKR (normalizedPhase_square_compatible DL DR hF t)

theorem normalizedPhase_section_square_compact (hW : Commute PL PR) (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E)) :
    composeOperator (sec DL.F DR.F) (sec DL.F DR.F)-operatorId ((P).fieldPair.toBanachPair) ∈ (P).fieldPair.toBanachPair.compactOperators := by
  have h := normalizedSectionOperator_evaluates DL DR len hproper hD DL.F DR.F
  have he := (h.comp h).sub FieldPair.Evaluates.id
  have hE : (P).fieldPair.Evaluates (composeOperator (sec DL.F DR.F) (sec DL.F DR.F)-operatorId ((P).fieldPair.toBanachPair))
      (fun t => op (DL.F*DL.F-1) (DR.F*DR.F-1) t) := by
    constructor
    · intro y t
      rw [← normalizedPhase_square_defect DL DR len hproper hD t]
      exact he.left y t
    · intro x t
      rw [← normalizedPhase_square_defect DL DR len hproper hD t]
      exact he.right x t
  exact normalizedSectionOperator_compact DL DR len hproper hD hW _ _ continuous_const continuous_const
    (fun _ => hKL) (fun _ => hKR) (normalizedPhase_square_compatible DL DR hF) _ hE

end Bost.Lafforgue.Dirac

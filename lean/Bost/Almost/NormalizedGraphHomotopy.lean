module

public import Bost.Almost.NormalizedPairGrading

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

def normalizedGraphFiberCycle (ΓL ΓR : E →L[ℂ] E)
    (hΓ : ∀ t : I, star ΓL*(Q t)=(Q t)*ΓR)
    (hΓL : ΓL*ΓL=1) (hΓR : ΓR*ΓR=1)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR)
    (hoddL : DL.F*ΓL= -(ΓL*DL.F)) (hoddR : ΓR*DR.F= -(DR.F*ΓR))
    (hW : Commute PL PR) (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E))
    (t : I) : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len :=
  let hΓm := fun t => normalizedFiberOperator_apply_module DL DR len hproper hD ΓL ΓR t (hΓ t)
  let hTm := fun t => normalizedFiberOperator_apply_module DL DR len hproper hD DL.F DR.F t (hF t)
  let hΓsq := normalizedGrading_square DL DR len hproper hD ΓL ΓR hΓL hΓR
  let hΓtr := normalizedGrading_equivariant DL DR len hproper hD ΓL ΓR hΓgL hΓgR
  let hod := normalizedGrading_odd DL DR len hproper hD ΓL ΓR hoddL hoddR
  let hKf := fun t g => (phaseFiberTranslate_eq DL DR len hproper hD t g).symm ▸ phaseFiberTranslate_compact DL DR len hproper hD hW hF t g
  let hCf := fun t => (phaseFiberTranslate_continuous DL DR len hproper hD t).congr fun g => (phaseFiberTranslate_eq DL DR len hproper hD t g).symm
  let hsqf := normalizedPhase_fiber_square_compact DL DR len hproper hD hW hF hKL hKR
  (P).fieldPair.fiberCycle (A) (op ΓL ΓR) (op DL.F DR.F) hΓm hTm hΓsq hΓtr hod hKf hCf hsqf t

def normalizedGraphFieldHomotopy (ΓL ΓR : E →L[ℂ] E)
    (hΓ : ∀ t : I, star ΓL*(Q t)=(Q t)*ΓR)
    (hΓL : ΓL*ΓL=1) (hΓR : ΓR*ΓR=1)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR)
    (hoddL : DL.F*ΓL= -(ΓL*DL.F)) (hoddR : ΓR*DR.F= -(DR.F*ΓR))
    (hW : Commute PL PR) (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E)) :
    BanachHomotopy (normalizedGraphFiberCycle DL DR len hproper hD ΓL ΓR hΓ hΓL hΓR hΓgL hΓgR hoddL hoddR hW hF hKL hKR 0) (normalizedGraphFiberCycle DL DR len hproper hD ΓL ΓR hΓ hΓL hΓR hΓgL hΓgR hoddL hoddR hW hF hKL hKR 1) := by
  let hΓm := fun t => normalizedFiberOperator_apply_module DL DR len hproper hD ΓL ΓR t (hΓ t)
  let hTm := fun t => normalizedFiberOperator_apply_module DL DR len hproper hD DL.F DR.F t (hF t)
  let hΓsq := normalizedGrading_square DL DR len hproper hD ΓL ΓR hΓL hΓR
  let hΓtr := normalizedGrading_equivariant DL DR len hproper hD ΓL ΓR hΓgL hΓgR
  let hod := normalizedGrading_odd DL DR len hproper hD ΓL ΓR hoddL hoddR
  let hK := phaseSectionTranslate_compact DL DR len hproper hD hW hF
  let hC := phaseSectionTranslate_continuous DL DR len hproper hD
  let hs := normalizedPhase_section_square_compact DL DR len hproper hD hW hF hKL hKR
  let hKf := fun t g => (phaseFiberTranslate_eq DL DR len hproper hD t g).symm ▸ phaseFiberTranslate_compact DL DR len hproper hD hW hF t g
  let hCf := fun t => (phaseFiberTranslate_continuous DL DR len hproper hD t).congr fun g => (phaseFiberTranslate_eq DL DR len hproper hD t g).symm
  let hsqf := normalizedPhase_fiber_square_compact DL DR len hproper hD hW hF hKL hKR
  exact (P).fieldPair.fieldHomotopy (A) (sec ΓL ΓR) (sec DL.F DR.F) (op ΓL ΓR) (op DL.F DR.F)
    (normalizedSectionOperator_evaluates DL DR len hproper hD ΓL ΓR) (normalizedSectionOperator_evaluates DL DR len hproper hD DL.F DR.F)
    hΓm hTm hΓsq hΓtr hod hK hC hs
    ((DL.toInterpolationSide len hproper).conjugate.field_emb_dense) ((DR.toInterpolationSide len hproper).field_emb_dense) hKf hCf hsqf

def normalizedGraphHomotopy (ΓL ΓR : E →L[ℂ] E)
    (hΓ : ∀ t : I, star ΓL*(Q t)=(Q t)*ΓR)
    (hΓL : ΓL*ΓL=1) (hΓR : ΓR*ΓR=1)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR)
    (hoddL : DL.F*ΓL= -(ΓL*DL.F)) (hoddR : ΓR*DR.F= -(DR.F*ΓR))
    (hW : Commute PL PR) (hF : ∀ t : I, star DL.F*(Q t)=(Q t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E)) :
    Σ c₀ : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len,
      Σ c₁ : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len, BanachHomotopy c₀ c₁ :=
  ⟨_,_,normalizedGraphFieldHomotopy DL DR len hproper hD ΓL ΓR hΓ hΓL hΓR hΓgL hΓgR hoddL hoddR hW hF hKL hKR⟩

end Bost.Lafforgue.Dirac

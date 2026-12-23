module

public import Bost.Almost.NormalizedGraphHomotopy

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

local notation "L" => InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)
local notation "R" => DR.toInterpolationSide len hproper

variable (ΓL ΓR : E →L[ℂ] E)
    (hΓ : ∀ t : I, star ΓL*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=
      (hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*ΓR)
    (hΓL : ΓL*ΓL=1) (hΓR : ΓR*ΓR=1)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR)
    (hoddL : DL.F*ΓL= -(ΓL*DL.F)) (hoddR : ΓR*DR.F= -(DR.F*ΓR))
    (hW : Commute (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)))
    (hF : ∀ t : I, star DL.F*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=
      (hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E))

local notation "X" t => normalizedGraphFiberCycle DL DR len hproper hD ΓL ΓR hΓ hΓL hΓR hΓgL hΓgR hoddL hoddR hW hF hKL hKR t

variable (t : I) 
    (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ)
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) len)
    (l : Conj E ≃L[ℂ] y.E.Left) (r : E ≃L[ℂ] y.E.Right)
    (hL : ∀ a z, y.E.left a z=a • z) (hR : ∀ a z, y.E.right a z=a • z)
    (hLS : ∀ a z, y.cov.left a z=a • z) (hRS : ∀ a z, y.cov.right.representation a z=a • z)
    (hP : ∀ z w, y.E.pairing (l z) (r w)=normalizedPairing DL DR t z w)
    (hLG : ∀ g z, l (Conj.map (DL.interpolatedOp t g) z)=y.cov.group.leftAction.action g (l z))
    (hRG : ∀ g w, r (DR.interpolatedOp t g w)=y.cov.group.rightAction.action g (r w))
    (hLΓ : ∀ z, l (Conj.map ΓL z)=y.grading.1 (l z)) (hRΓ : ∀ w, r (ΓR w)=y.grading.2 (r w))
    (hLF : ∀ z, l (Conj.map DL.F z)=y.op.1 (l z)) (hRF : ∀ w, r (DR.F w)=y.op.2 (r w))

def normalizedGraphFiberIso : (X t).Iso y where
  left := ((L).iso t).symm.trans l
  right := ((R).iso t).symm.trans r
  left_coeff a z := by
    change l (((L).iso t).symm (a • z))=y.E.left a (l (((L).iso t).symm z))
    rw [hL]
    exact (congrArg l (((L).iso t).symm.map_smul a z)).trans (l.map_smul a _)
  right_coeff a w := by
    change r (((R).iso t).symm (a • w))=y.E.right a (r (((R).iso t).symm w))
    rw [hR]
    exact (congrArg r (((R).iso t).symm.map_smul a w)).trans (r.map_smul a _)
  pairing z w := hP (((L).iso t).symm z) (((R).iso t).symm w)
  left_group g z := by
    change l (((L).iso t).symm ((L).iso t (Conj.map (DL.interpolatedOp t g) (((L).iso t).symm z)))) = _
    exact congrArg l (((L).iso t).symm_apply_apply _)|>.trans (hLG g _)
  right_group g w := by
    change r (((R).iso t).symm ((R).iso t (DR.interpolatedOp t g (((R).iso t).symm w)))) = _
    exact congrArg r (((R).iso t).symm_apply_apply _)|>.trans (hRG g _)
  left_source a z := by
    change l (((L).iso t).symm (a • z))=y.cov.left a (l (((L).iso t).symm z))
    rw [hLS]
    exact (congrArg l (((L).iso t).symm.map_smul a z)).trans (l.map_smul a _)
  right_source a w := by
    change r (((R).iso t).symm (a • w))=y.cov.right.representation a (r (((R).iso t).symm w))
    rw [hRS]
    exact (congrArg r (((R).iso t).symm.map_smul a w)).trans (r.map_smul a _)
  left_grading z := by
    change l (((L).iso t).symm ((L).iso t (Conj.map ΓL (((L).iso t).symm z)))) = _
    exact congrArg l (((L).iso t).symm_apply_apply _)|>.trans (hLΓ _)
  right_grading w := by
    change r (((R).iso t).symm ((R).iso t (ΓR (((R).iso t).symm w)))) = _
    exact congrArg r (((R).iso t).symm_apply_apply _)|>.trans (hRΓ _)
  left_op z := by
    change l (((L).iso t).symm ((L).iso t (Conj.map DL.F (((L).iso t).symm z)))) = _
    exact congrArg l (((L).iso t).symm_apply_apply _)|>.trans (hLF _)
  right_op w := by
    change r (((R).iso t).symm ((R).iso t (DR.F (((R).iso t).symm w)))) = _
    exact congrArg r (((R).iso t).symm_apply_apply _)|>.trans (hRF _)

end Bost.Lafforgue.Dirac

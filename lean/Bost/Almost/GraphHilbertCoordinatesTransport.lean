module

public import Bost.Almost.GraphCycleTransport

@[expose] public noncomputable section

open Set Topology Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {len : ContinuousLength G}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {DL DR : NormalizedGraphData (E:=E) (G:=G)}
  {hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r}}
  {hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1}
  {Γ : E→L[ℂ] E} {H : GraphHodgeCycleData DL DR Γ}
  {z : BanachKK.{0} (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len}
  {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X'] [NormedSpace ℂ X']

theorem normalizedGraph_toKK_of_coordinates
    (hz : (H.fiber len hproper hD 0).toKK=z)
    (y : BanachCycle.{0} (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len)
    (l₀ : Conj E ≃L[ℂ] X') (r₀ : E ≃L[ℂ] X) (l' : X' ≃L[ℂ] y.E.Left) (r' : X ≃L[ℂ] y.E.Right)
    (hL : ∀ a v, y.E.left a v=a • v) (hR : ∀ a v, y.E.right a v=a • v)
    (hLS : ∀ a v, y.cov.left a v=a • v) (hRS : ∀ a v, y.cov.right.representation a v=a • v)
    (hP : ∀ v w, y.E.pairing (l' (l₀ v)) (r' (r₀ w))=normalizedPairing DL DR 0 v w)
    (hRG : ∀ g w, r' (r₀ (DR.interpolatedOp 0 g w))=y.cov.group.rightAction.action g (r' (r₀ w)))
    (hRΓ : ∀ w, r' (r₀ (Γ w))=y.grading.2 (r' (r₀ w)))
    (hy : ∀ a : ℂ, y.cov.sourceOperator a=a • operatorId y.E)
    (Dy Jy : y.E.Operator) (hDy : y.E.IsModuleOperator Dy) (hJy : y.InE Dy Jy)
    (hY : y.op=Dy+composeOperator Jy (composeOperator Dy Jy))
    (hDiff : ∀ w, r' (r₀ (DR.differential w))=Dy.2 (r' (r₀ w))) :
    y.toKK=z := by
  let f := normalizedGraphBaseIso_of_right DL DR hproper hD Γ H 0 y (l₀.trans l') (r₀.trans r') hL hR hLS hRS hP hRG hRΓ
  have hf : f.pullOperator Dy=H.differential len hproper hD := by
    apply normalizedGraphBaseIso_pull_right DL DR hproper hD Γ H 0 y (l₀.trans l') (r₀.trans r') hL hR hLS hRS hP _ _ _ _
      DL.differential DR.differential Dy hDy H.differential_pair
    exact hDiff
  refine (f.compare_contraction (H.source len hproper hD 0) hy (H.differential len hproper hD)
    (H.contraction len hproper hD) (H.differential_inD len hproper hD) (H.op_eq len hproper hD)
    (H.differential_sq len hproper hD) (H.contraction_sq len hproper hD) Dy Jy hJy hY hf).trans hz

end Bost.Lafforgue.Dirac

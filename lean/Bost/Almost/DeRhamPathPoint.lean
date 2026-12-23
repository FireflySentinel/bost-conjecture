module

public import Bost.Almost.DeRhamParameters
public import Bost.Almost.DeRhamZeroEndpoint
public import Bost.Almost.DeRhamFieldOdd
public import Bost.Almost.DeRhamContractionCornerBounds
public import Bost.Almost.DeRhamContractionParameter
public import Bost.Almost.DeRhamFieldDifferentialDefect
public import Bost.Almost.DeRhamFieldContractionPolynomial
public import Bost.Almost.FieldFiberCompact
public import Bost.Almost.GraphHilbertChartDefs
public import Bost.Almost.GraphHilbertCharts
public import Bost.Almost.GraphHilbertChartDifferential
public import Bost.Almost.GraphHilbertPairing
public import Bost.Almost.GraphHilbertGroup
public import Bost.Almost.GraphHilbertGradeNormalized
public import Bost.Almost.GraphHilbertSimilarity
public import Bost.Almost.GraphHilbertTargets
public import Bost.Almost.GraphHilbertCoordPairing
public import Bost.Almost.GraphHilbertCoordGrade
public import Bost.Almost.GraphHilbertCoordinatesTransport
public import Bost.Almost.GraphCycleTransport
public import Bost.Almost.HilbertLeftGraph
public import Bost.Almost.DeRhamFieldGrade
public import Bost.Almost.GraphHilbertCoordinates

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal unitInterval

namespace Bost.Lafforgue.Chart

local instance deRhamPathPointUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

attribute [local irreducible] deRhamCorrectedD

theorem deRhamPoint_toKK
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q) {u : ℝ} {p₀ q₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ q₀)]
    [p₀.HolderConjugate q₀] (hu : u=0) (hp₂ : p₀=2) (hq₂ : q₀=2)
    (hu₀ : 0≤u) (hp₀ : p₀ ≠ ∞) {b β : ℝ} (hb : b=β) (hβ : C.region β 2) (n : ℕ) (hn : n≠0)
    (hG : ‖((b/n:ℝ):ℂ) • C.rhoWedgeGraph (t := u) (p := p₀)*C.localKGraph (s := u) hp₀‖ < 1)
    (hA : ‖((b/n:ℝ):ℂ) • C.rhoWedgeOp u p₀*C.KOp (s := u) hp₀‖ < 1)
    {len : ContinuousLength Q} (hproper : ∀ R, IsCompact {g : Q | len g≤R})
    (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
      (IsometricAction.trivial : IsometricAction ℂ Q ℂ) len)
    (l : C.EdomDual (s := u) (p := p₀) (q := q₀) ≃L[ℂ] y.E.Left)
    (r : C.Edom u p₀ ≃L[ℂ] y.E.Right)
    (hLP : ∀ b v, y.E.left b v=b • v) (hRP : ∀ b w, y.E.right b w=b • w)
    (hLS : ∀ b v, y.cov.left b v=b • v) (hRS : ∀ b w, y.cov.right.representation b w=b • w)
    (hP : ∀ v w, y.E.pairing (l v) (r w)=C.formBilinear (s := u) (p := p₀) (q := q₀) v.val.1 w.val.1)
    (hGR : ∀ g w, r ((C.deRhamRightActionAt hu₀ hp₀).action g w)=y.cov.group.rightAction.action g (r w))
    (hΓR : ∀ w, r (C.deRhamRightGrade w)=y.grading.2 (r w))
    (hSource : ∀ b : ℂ, y.cov.sourceOperator b=b • operatorId y.E)
    (D J : y.E.Operator) (hD : y.E.IsModuleOperator D) (hJ : y.InE D J)
    (hY : y.op=D+composeOperator J (composeOperator D J))
    (Dc : C.Edom u p₀ →L[ℂ] C.Edom u p₀) (hDc : Dc=C.deRhamCorrectedD hp₀ b n hG)
    (hDi : ∀ w, r (Dc w)=D.2 (r w)) :
    y.toKK=(iota len (C.deRhamOrdinaryPhaseCycle hβ)).toKK := by
  subst u
  subst p₀
  subst q₀
  subst b
  subst Dc
  obtain rfl : hp₀ = ENNReal.ofNat_ne_top := rfl
  obtain rfl : ‹Fact (1 ≤ (2:ℝ≥0∞))› = graphCoordFinalExp := rfl
  obtain rfl : ‹Fact (1 ≤ (2:ℝ≥0∞))› = graphCoordFinalExp := rfl
  refine C.deRhamOrdinaryPhase_toKK_of_graphContraction n ?_ hβ ?_ hn hproper y l r hLP hRP hLS hRS
    ?_ ?_ ?_ hSource D J hD hJ hY ?_
  · exact hA
  · exact hG
  · exact hP
  · exact hGR
  · exact hΓR
  · rw [show (graphTargetsExp : Fact (1 ≤ (2:ℝ≥0∞))) = graphCoordFinalExp from rfl]
    exact hDi

end Bost.Lafforgue.Chart

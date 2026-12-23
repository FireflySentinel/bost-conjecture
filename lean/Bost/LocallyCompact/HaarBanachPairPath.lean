module

public import Bost.LocallyCompact.BanachPairPath
public import Bost.LocallyCompact.BanachPairFiberOperators

@[expose] public section

noncomputable section
open scoped unitInterval
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Bost.Analytic
  Bost.Analytic.BanachPair Bost.LocallyCompact.WeightedHaarCrossedProduct

namespace Bost.LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (L : ContinuousLength G) (E : BanachPair 𝕜 B)
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem compLpL_rightInverse {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V →L[𝕜] W) (s : W →L[𝕜] V) (h : Function.RightInverse s e) :
    Function.RightInverse (s.compLpL 1 μ) (e.compLpL 1 μ) := by
  intro x
  apply Lp.ext
  refine (e.coeFn_compLpL (s.compLpL 1 μ x)).trans
    ((s.coeFn_compLpL x).mono (fun g hg => ?_))
  exact (congrArg e hg).trans (h (x g))

local notation "P" => (haarDescendedBanachPair (sectionAction (J := I) β) μ L E.pathPair)
local notation "F" => (haarDescendedBanachPair β μ L E)

def haarPathPairEvaluation (t : I) :
    MapOver (pathEvaluationAt (β := β) (μ := μ) (L := L) t) P F :=
  HaarBanachPair.descendMapOver (E.pathPairEvaluation t)
    (continuous_pathEvalFamily.comp (continuous_const.prodMk continuous_id))
    (pathEval_equivariant t) μ L

theorem haarPathPairEvaluation_left_split (t : I) :
    Function.RightInverse ((constSection (𝕜 := 𝕜) (V := E.Left)).compLpL 1 μ)
      (haarPathPairEvaluation β μ L E t).left :=
  compLpL_rightInverse μ (E.pathPairEvaluation t).left constSection (E.pathPairEvaluation_left_const t)

theorem haarPathPairEvaluation_right_split (t : I) :
    Function.RightInverse ((constSection (𝕜 := 𝕜) (V := E.Right)).compLpL 1 μ)
      (haarPathPairEvaluation β μ L E t).right :=
  compLpL_rightInverse μ (E.pathPairEvaluation t).right constSection (E.pathPairEvaluation_right_const t)

def haarPathCompactEvaluation (t : I) :=
  (haarPathPairEvaluation β μ L E t).fiberCompact
    ((constSection (𝕜 := 𝕜) (V := E.Left)).compLpL 1 μ)
    ((constSection (𝕜 := 𝕜) (V := E.Right)).compLpL 1 μ)
    (haarPathPairEvaluation_left_split β μ L E t) (haarPathPairEvaluation_right_split β μ L E t)

def continuous_haarPathCompactEvaluation (t : I) :=
  (haarPathPairEvaluation β μ L E t).continuous_fiberCompact _ _
    (haarPathPairEvaluation_left_split β μ L E t) (haarPathPairEvaluation_right_split β μ L E t)

end Bost.LocallyCompact

module

public import Bost.LocallyCompact.HaarBanachPairPath
public import Bost.LocallyCompact.BanachPairFiberContinuity
public import Bost.Analytic.RelativeClutchHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval Topology
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap MulOpposite
  Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [MeasurableSpace G] (μ : Measure G)

section VectorEvaluation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def pathLpEval (t : I) : Lp C(I, V) 1 μ →L[𝕜] Lp V 1 μ :=
  (ContinuousMap.evalCLM 𝕜 t).compLpL 1 μ

private theorem norm_pathLpEval_le (t : I) : ‖pathLpEval (𝕜 := 𝕜) (V := V) μ t‖ ≤ 1 := by
  apply (ContinuousLinearMap.norm_compLpL_le _).trans
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  simpa only [one_mul, ContinuousMap.evalCLM_apply] using x.norm_coe_le_norm t

private theorem norm_constSectionLp_le : ‖(constSection (𝕜 := 𝕜) (V := V)).compLpL 1 μ‖ ≤ 1 := by
  apply (ContinuousLinearMap.norm_compLpL_le _).trans
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl

theorem continuous_pathLpEval (x : Lp C(I, V) 1 μ) :
    Continuous (fun t : I => pathLpEval (𝕜 := 𝕜) μ t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  let D (s : I) : ℝ := ∫ g, ‖x g s - x g t‖ ∂μ
  have hD : ContinuousAt D t := by
    apply continuousAt_of_dominated (bound := fun g => 2 * ‖x g‖)
    · apply Eventually.of_forall
      intro s
      exact ((((ContinuousMap.evalCLM 𝕜 s).continuous.comp_aestronglyMeasurable (L1.integrable_coeFn x).1).sub
        ((ContinuousMap.evalCLM 𝕜 t).continuous.comp_aestronglyMeasurable (L1.integrable_coeFn x).1))).norm
    · apply Eventually.of_forall
      intro s
      apply ae_of_all
      intro g
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (x g s) (x g t), (x g).norm_coe_le_norm s, (x g).norm_coe_le_norm t]
    · exact (L1.integrable_coeFn x).norm.const_mul 2
    · exact ae_of_all μ fun g => (((x g).continuous.sub continuous_const).norm).continuousAt
  have hzero : D t = 0 := by simp [D]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hD.eventually_lt continuousAt_const (hzero ▸ hε)] with s hs
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have he : (fun g => ‖(pathLpEval (𝕜 := 𝕜) μ s x - pathLpEval (𝕜 := 𝕜) μ t x) g‖)
      =ᵐ[μ] fun g => ‖x g s - x g t‖ := by
    filter_upwards [Lp.coeFn_sub (pathLpEval (𝕜 := 𝕜) μ s x) (pathLpEval (𝕜 := 𝕜) μ t x),
      (ContinuousMap.evalCLM 𝕜 s).coeFn_compLpL x, (ContinuousMap.evalCLM 𝕜 t).coeFn_compLpL x]
      with g h hg hk
    exact congrArg norm (h.trans (congrArg₂ (· - ·) hg hk))
  rwa [integral_congr_ae he]

end VectorEvaluation

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]
    (L : ContinuousLength G) (E : BanachPair 𝕜 B)
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]

local notation "ev" => haarPathPairEvaluation β μ L E
local notation "constLeft" => ContinuousLinearMap.compLpL 1 μ (constSection (𝕜 := 𝕜) (V := E.Left))
local notation "constRight" => ContinuousLinearMap.compLpL 1 μ (constSection (𝕜 := 𝕜) (V := E.Right))

theorem norm_haarPathFiberOperator_le (t : I) : ‖(ev t).fiberOperator constLeft constRight‖ ≤ 1 :=
  (ev t).norm_fiberOperator_le _ _
    (fun x => (le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg x) (norm_pathLpEval_le μ t)))
    (fun x => (le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg x) (norm_pathLpEval_le μ t)))
    (fun x => (le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg x) (norm_constSectionLp_le μ)))
    (fun x => (le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg x) (norm_constSectionLp_le μ)))

def continuous_haarPathCompactEvaluation_family :=
  continuous_fiberCompact_family ev constLeft constRight
    (haarPathPairEvaluation_left_split β μ L E) (haarPathPairEvaluation_right_split β μ L E)
    (norm_haarPathFiberOperator_le μ β L E)
    (fun x => continuous_pathLpEval (𝕜 := 𝕜) μ x)
    (fun x => continuous_pathLpEval (𝕜 := 𝕜) μ x)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def haarPathCompactK_endpoints (j : ℤ) :=
  fiberCompactK_endpoints constLeft constRight ev
    (haarPathPairEvaluation_left_split β μ L E) (haarPathPairEvaluation_right_split β μ L E)
    (norm_haarPathFiberOperator_le μ β L E)
    (fun x => continuous_pathLpEval (𝕜 := 𝕜) μ x)
    (fun x => continuous_pathLpEval (𝕜 := 𝕜) μ x) j

variable [NeZero (BottData.c 𝕜)]

def haarPathCompactKZero_eq_of_evaluated {ι : Type} [Fintype ι] [DecidableEq ι] :=
  fun p p₀ p₁ => NormalizedIdealProjection.kZeroClass_eq_of_algHomotopy (ι := ι)
    (J := (haarDescendedBanachPair (sectionAction (J := I) β) μ L E.pathPair).compactOperatorIdeal.asIdeal)
    (K := (haarDescendedBanachPair β μ L E).compactOperatorIdeal.asIdeal)
    p p₀ p₁ (haarPathCompactEvaluation β μ L E) (continuous_haarPathCompactEvaluation_family μ β L E)

end Bost.LocallyCompact

module

public import Bost.Almost.InducedAverageOperator
public import Bost.Almost.InducedSectionMap

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K]
    {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {β : IsometricAction ℂ K B} {γ : IsometricAction ℂ K C} [β.PreservesStar] [γ.PreservesStar]
    (E : EquivariantHilbertModule β) (F : EquivariantHilbertModule γ)
    [E.StronglyContinuous] [F.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)
    (T : E.hilbert.V →L[ℂ] F.hilbert.V) (hT : ∀ k x, T (E.act k x) = F.act k (T x))
    (U : E.hilbert.V →L[ℂ] E.hilbert.V) (V : F.hilbert.V →L[ℂ] F.hilbert.V)
    (hU : ∀ x, T (U x) = V (T x))

set_option backward.isDefEq.respectTransparency false

omit [β.PreservesStar] [γ.PreservesStar] in
include hT hU in
theorem inducedAverage_intertwine (g : G) (x : E.hilbert.V) :
    T (inducedAverageCLM K E μ hK P U g x) = inducedAverageCLM K F μ hK P V g (T x) := by
  let f : K → E.hilbert.V := fun k => P.kernel g k • E.translateMap k U x
  have hf : Integrable f μ := inducedAverage_integrable K E μ hK P U g x
  have he : (∫ k : K, (T.restrictScalars ℝ) (f k) ∂μ) = T (∫ k : K, f k ∂μ) :=
    @ContinuousLinearMap.integral_comp_comm K E.hilbert.V F.hilbert.V _ μ ℝ _ _ _ _ _ _ _ _ _ (T.restrictScalars ℝ) f hf
  change T (∫ k : K, P.kernel g k • E.translateMap k U x ∂μ) =
    ∫ k : K, P.kernel g k • F.translateMap k V (T x) ∂μ
  rw [← he]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change T (P.kernel g k • E.translateMap k U x) = P.kernel g k • F.translateMap k V (T x)
  rw [map_smul_of_tower,E.translateMap_apply,F.translateMap_apply,hT,hU,hT]

include hT hU in
omit [β.PreservesStar] [γ.PreservesStar] in
theorem inducedAverageField_intertwine (x : InducedSections K E) :
    inducedSectionMap K E F T hT ((inducedAverageField K E μ hK P U).toCLM x) =
      (inducedAverageField K F μ hK P V).toCLM (inducedSectionMap K E F T hT x) := by
  apply Subtype.ext
  ext g
  exact inducedAverage_intertwine K E F μ hK P T hT U V hU g (x.val g)

end Bost.Lafforgue.Dirac

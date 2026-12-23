module

public import Bost.LocallyCompact.HaarKasparovFiberL1
public import Bost.LocallyCompact.HaarKasparovLeftModule
public import Bost.LocallyCompact.KasparovAveragingCompact

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped unitInterval

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [α.PreservesStar] [β.StronglyContinuous] [β.PreservesStar]
    {P : ContinuousKasparovCycle α (sectionAction (J := I) β)} {t : I} {c : ContinuousKasparovCycle α β}
    (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle)
    [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance fiberOperatorPathOrder : PartialOrder C(I, B) := CStarAlgebra.spectralOrder C(I, B)
local instance fiberOperatorPathStarOrder : StarOrderedRing C(I, B) := CStarAlgebra.spectralOrderedRing C(I, B)


omit [T2Space G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B]
    [α.StronglyContinuous] [α.PreservesStar] [β.StronglyContinuous] [β.PreservesStar]
    [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem map_averageOperatorL1 (w : Lp ℝ 1 μ) (x : P.E.hilbert.V) :
    e.map (P.E.averageOperatorL1 μ P.operator.val w x) =
      c.E.averageOperatorL1 μ c.operator.val w (e.map x) := by
  let L := e.map.restrictScalars ℝ
  have hw := L1.integrable_coeFn w
  change L (∫ g, w g • P.E.translateMap g P.operator.val x ∂μ) =
    ∫ g, w g • c.E.translateMap g c.operator.val (L x) ∂μ
  rw [← L.integral_comp_comm (P.E.integrable_weighted_orbit μ P.operator.val hw x)]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change L (w g • P.E.translateMap g P.operator.val x) =
    w g • c.E.translateMap g c.operator.val (e.map x)
  rw [map_smul, P.E.translateMap_apply, c.E.translateMap_apply]
  change w g • e.map (P.E.act g (P.operator.val (P.E.act g⁻¹ x))) =
    w g • c.E.act g (c.operator.val (c.E.act g⁻¹ (e.map x)))
  simp only [e.action, e.operator]

omit [PartialOrder B] [StarOrderedRing B] [α.StronglyContinuous] [α.PreservesStar]
    [β.PreservesStar] in
theorem haarL1Map_compLpL (F : P.E.hilbert.V →L[ℂ] P.E.hilbert.V)
    (T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) (h : ∀ x, e.map (F x) = T (e.map x))
    (x : Lp P.E.hilbert.V 1 μ) :
    e.haarL1Map μ (F.compLpL 1 μ x) = T.compLpL 1 μ (e.haarL1Map μ x) := by
  apply Lp.ext
  filter_upwards [e.haarL1Map_ae μ (F.compLpL 1 μ x), F.coeFn_compLpL x,
    T.coeFn_compLpL (e.haarL1Map μ x), e.haarL1Map_ae μ x] with g h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,h]

theorem haarL1Map_left (f : HaarCrossedProduct α μ) (x : Lp P.E.hilbert.V 1 μ) :
    e.haarL1Map μ (P.haarL1Left μ f x) = c.haarL1Left μ f (e.haarL1Map μ x) := by
  apply Lp.ext
  filter_upwards [e.haarL1Map_ae μ (P.haarL1Left μ f x), P.haarL1Left_ae μ f x,
    c.haarL1Left_ae μ f (e.haarL1Map μ x),
    (P.integrable_haarLeftKernel μ f.integrable (L1.integrable_coeFn x)).prod_left_ae]
    with h h₁ h₂ h₃ hh
  rw [h₁,h₂,h₃, ← e.map.integral_comp_comm hh]
  apply integral_congr_ae
  have hx := ((quasiMeasurePreserving_mul_right μ h).comp (quasiMeasurePreserving_inv μ)).ae (e.haarL1Map_ae μ x)
  filter_upwards [hx] with g hg
  change e.map (P.representation (f g) (P.E.act g (x (g⁻¹*h)))) =
    c.representation (f g) (c.E.act g (e.haarL1Map μ x (g⁻¹*h)))
  rw [e.representation,e.action]
  exact congrArg (fun z => c.representation (f g) (c.E.act g z))
    (show e.haarL1Map μ x (g⁻¹*h) = e.map (x (g⁻¹*h)) from hg).symm

def haarSmoothedFiberEvaluation (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    KasparovFiberEvaluation (P.haarSmoothedCycle μ w hw).toKasparovCycle t
      (c.haarSmoothedCycle μ w hw).toKasparovCycle where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading := e.grading
  representation := e.representation
  operator := e.map_averageOperatorL1 μ w

end Bost.Analytic.KasparovFiberEvaluation

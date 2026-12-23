module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarRankOneApproximation
public import Bost.LocallyCompact.HaarWeightedCommutator
public import Bost.LocallyCompact.HaarWeightedLocalizedOperator

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact.WeightedPairedCovariance


variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [α.StronglyContinuous] [β.StronglyContinuous]
    {L : ContinuousLength G} {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]
    [CompleteSpace E.compactOperators]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ

attribute [local instance] compactCoefficientGroup compactCoefficientSpace
  compactHaarSemiNormedGroup compactHaarAddCommMonoid compactHaarAddMonoid

theorem haarPairedCommutator_mem_compact (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
    let R := P.haarPairedRepresentation μ M b
    let S := haarDescendedBanachOperator β μ M E T
    composeOperator S R - composeOperator R S ∈ (haarDescendedBanachPair β μ M E).compactOperators := by
  dsimp only
  rw [P.haarPairedCommutator_eq μ M hT a]
  exact haarCompactConvolution_mem_compact P.group μ M _

theorem haarLocalizedOperator_mem_compact (M : ContinuousLength G) (T : E.Operator)
    (h : ∀ a, composeOperator T (P.sourceOperator a) ∈ E.compactOperators)
    (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    composeOperator (haarDescendedBanachOperator β μ M E T) (P.haarPairedRepresentation μ M a) ∈
      (haarDescendedBanachPair β μ M E).compactOperators := by
  rw [P.haarLocalizedOperator_eq μ M T h a]
  exact haarCompactConvolution_mem_compact P.group μ M _

theorem haarSquareDefect_mem_compact (M : ContinuousLength G) (T : E.Operator)
    (h : ∀ a, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator a) ∈ E.compactOperators) (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    let S := haarDescendedBanachOperator β μ M E T
    let J := haarDescendedBanachPair β μ M E
    composeOperator (composeOperator S S - (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right))
      (P.haarPairedRepresentation μ M a) ∈ J.compactOperators := by
  dsimp only
  have h' := P.haarLocalizedOperator_mem_compact μ M
    (composeOperator T T - (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right)) h a
  rw [haarDescendedBanachOperator_sub, haarDescendedBanachOperator_compose, haarDescendedBanachOperator_id] at h'
  exact h'

omit [LocallyCompactSpace G] [T2Space G] [CompleteSpace ↥E.compactOperators] in
theorem haarPairedCommutator_eq_zero (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T)
    (hComm : ∀ a, composeOperator T (P.sourceOperator a) = composeOperator (P.sourceOperator a) T)
    (hEquiv : ∀ g a, composeOperator (P.group.translate g T - T) (P.sourceOperator a) = 0)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
    let R := P.haarPairedRepresentation μ M b
    let S := haarDescendedBanachOperator β μ M E T
    composeOperator S R - composeOperator R S = 0 := by
  dsimp only
  rw [P.haarPairedCommutator_eq μ M hT a]
  have hz (g : G) (a : A) : P.twistedCommutator T g a = 0 := by
    rw [P.twistedCommutator_decompose, hEquiv, hComm, sub_self, map_zero, sub_zero]
  have hc : P.compactCommutatorL1 μ M hT a = 0 := by
    apply Lp.ext
    filter_upwards [P.compactCommutatorL1_ae μ M hT a, Lp.coeFn_zero E.compactOperators 1 μ] with g hg hzero
    rw [hg, hzero]
    change P.compactCommutatorCoefficient μ M hT a g = 0
    unfold compactCommutatorCoefficient
    rw [show (⟨P.twistedCommutator T g _, P.twistedCommutator_mem_compact hT g _⟩ : E.compactOperators) = 0 from
      Subtype.ext (hz g _), smul_zero]
  exact (congrArg (haarCompactConvolution P.group μ M) hc).trans
    (ContinuousLinearMap.map_zero (haarCompactConvolution P.group μ M))

omit [LocallyCompactSpace G] [T2Space G] [CompleteSpace ↥E.compactOperators] in
theorem haarSquareDefect_eq_zero (M : ContinuousLength G) (T : E.Operator)
    (h : ∀ a, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator a) = 0) (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    let S := haarDescendedBanachOperator β μ M E T
    let J := haarDescendedBanachPair β μ M E
    composeOperator (composeOperator S S - (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right))
      (P.haarPairedRepresentation μ M a) = 0 := by
  let U := composeOperator T T - (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right)
  let hU (a : A) : composeOperator U (P.sourceOperator a) ∈ E.compactOperators :=
    (h a).symm ▸ E.compactOperators.zero_mem
  have hC : P.localizedCoefficient U hU = 0 := by
    ext a : 1
    apply Subtype.ext
    exact h a
  have hzero : (P.localizedCoefficient U hU).compLpL 1 μ (a : Lp A 1 μ) = 0 := by
    rw [hC]
    apply Lp.ext
    filter_upwards [(0 : A →L[𝕜] E.compactOperators).coeFn_compLpL (a : Lp A 1 μ),
      Lp.coeFn_zero E.compactOperators 1 μ] with g hg hzero
    rw [hg, hzero, zero_apply]
    rfl
  have hD := (P.haarLocalizedOperator_eq μ M U hU a).trans
    ((congrArg (haarCompactConvolution P.group μ M) hzero).trans
      (ContinuousLinearMap.map_zero (haarCompactConvolution P.group μ M)))
  dsimp only [U] at hD
  rw [haarDescendedBanachOperator_sub, haarDescendedBanachOperator_compose, haarDescendedBanachOperator_id] at hD
  exact hD

end Bost.LocallyCompact.WeightedPairedCovariance

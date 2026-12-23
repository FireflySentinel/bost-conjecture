module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarWeightedCycle
public import Bost.LocallyCompact.BanachPairFredholm
public import Bost.Analytic.FredholmCornerProjection

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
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


structure InvariantModuleOperator where
  operator : E.Operator
  isModuleOperator : E.IsModuleOperator operator
  source_commutes (a : A) : composeOperator operator (P.sourceOperator a) =
    composeOperator (P.sourceOperator a) operator
  left_action_commutes (g : G) (x : E.Left) : operator.1 (P.group.leftAction.action g x) =
    P.group.leftAction.action g (operator.1 x)
  right_action_commutes (g : G) (x : E.Right) : operator.2 (P.group.rightAction.action g x) =
    P.group.rightAction.action g (operator.2 x)

def haarModuleOperator (M : ContinuousLength G) (T : E.Operator) (hT : E.IsModuleOperator T) :
    (haarDescendedBanachPair β μ M E).moduleOperatorAlgebra :=
  (haarDescendedBanachPair β μ M E).moduleOperator (haarDescendedBanachOperator β μ M E T)
    (haarDescendedBanachOperator_isModuleOperator β μ M E hT)

omit [LocallyCompactSpace G] [T2Space G] [CompleteSpace ↥E.compactOperators] in
theorem haarModuleOperator_mul (M : ContinuousLength G) (T S : E.Operator)
    (hT : E.IsModuleOperator T) (hS : E.IsModuleOperator S) :
    haarModuleOperator (β := β) μ M T hT * haarModuleOperator (β := β) μ M S hS =
      haarModuleOperator (β := β) μ M (composeOperator T S) (compose_isModuleOperator hT hS) := by
  apply Subtype.ext
  apply (haarDescendedBanachPair β μ M E).operatorComponents_injective
  exact (haarDescendedBanachOperator_compose β μ M E T S).symm

def haarSourceModuleOperator (M : ContinuousLength G) (b : WeightedHaarCrossedProduct α μ (M.add L)) :
    (haarDescendedBanachPair β μ M E).moduleOperatorAlgebra :=
  (haarDescendedBanachPair β μ M E).moduleOperator (P.haarPairedRepresentation μ M b)
    (P.haarPairedRepresentation_isModuleOperator μ M b)

omit [LocallyCompactSpace G] [T2Space G] [CompleteSpace ↥E.compactOperators] in
theorem haarSourceModuleOperator_idem (M : ContinuousLength G)
    (b : WeightedHaarCrossedProduct α μ (M.add L)) (hb : b * b = b) :
    P.haarSourceModuleOperator μ M b * P.haarSourceModuleOperator μ M b = P.haarSourceModuleOperator μ M b := by
  apply Subtype.ext
  apply Prod.ext
  · apply MulOpposite.unop_injective
    change (P.haarPairedRepresentation μ M b).1 * (P.haarPairedRepresentation μ M b).1 =
      (P.haarPairedRepresentation μ M b).1
    rw [← P.haarPairedRepresentation_mul_left μ M b b, hb]
  · change (P.haarPairedRepresentation μ M b).2 * (P.haarPairedRepresentation μ M b).2 =
      (P.haarPairedRepresentation μ M b).2
    rw [← P.haarPairedRepresentation_mul_right μ M b b, hb]

def haarCompressedFredholmProjection (M : ContinuousLength G) {T : E.Operator}
    (hT : E.IsModuleOperator T) (hc : P.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator a) ∈ E.compactOperators)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) (ha : a * a = a) :
    let J := haarDescendedBanachPair β μ M E
    NormalizedIdealProjection J.compactOperatorIdeal.asIdeal (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) 𝕜) := by
  let J := haarDescendedBanachPair β μ M E
  let inc := WeightedHaarCrossedProduct.weightInclusion (α := α) (μ := μ) (haarCommutatorLength_le (L := L) M)
  let b := inc a
  have hb : b * b = b := (map_mul inc a a).symm.trans (congrArg inc ha)
  let R := P.haarPairedRepresentation μ M b
  let S := haarDescendedBanachOperator β μ M E T
  let e := J.moduleOperator R (P.haarPairedRepresentation_isModuleOperator μ M b)
  let F := J.moduleOperator S (haarDescendedBanachOperator_isModuleOperator β μ M E hT)
  have he : e * e = e := by
    apply Subtype.ext
    apply Prod.ext
    · apply MulOpposite.unop_injective
      change R.1 * R.1 = R.1
      rw [← P.haarPairedRepresentation_mul_left μ M b b, hb]
    · change R.2 * R.2 = R.2
      rw [← P.haarPairedRepresentation_mul_right μ M b b, hb]
  have hcomm : e * F - F * e ∈ J.compactOperatorIdeal.asIdeal := by
    apply TwoSidedIdeal.mem_asIdeal.mpr
    apply (J.mem_compactOperatorIdeal _).mpr
    change composeOperator R S - composeOperator S R ∈ J.compactOperators
    simpa only [neg_sub] using J.compactOperators.neg_mem (P.haarPairedCommutator_mem_compact μ M hc a)
  have hsq' : (F * F - 1) * e ∈ J.compactOperatorIdeal.asIdeal := by
    apply TwoSidedIdeal.mem_asIdeal.mpr
    apply (J.mem_compactOperatorIdeal _).mpr
    exact P.haarSquareDefect_mem_compact μ M T hsq b
  let F' := compressedOperator e F
  have hF' : F' * F' - 1 ∈ J.compactOperatorIdeal.asIdeal :=
    compressedOperator_square_sub_mem J.compactOperatorIdeal.asIdeal e F he hcomm hsq'
  exact J.fredholmProjection F' F' hF' hF'

def haarGradedFredholmProjection (M : ContinuousLength G) {T : E.Operator}
    (hT : E.IsModuleOperator T) (hc : P.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator a) ∈ E.compactOperators)
    (u v : P.InvariantModuleOperator)
    (hu : composeOperator u.operator u.operator = u.operator)
    (hv : composeOperator v.operator v.operator = v.operator)
    (huT : composeOperator u.operator T = composeOperator T v.operator)
    (hvT : composeOperator v.operator T = composeOperator T u.operator)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) (ha : a * a = a) :
    let J := haarDescendedBanachPair β μ M E
    NormalizedIdealProjection J.compactOperatorIdeal.asIdeal (Bost.Spec.base (Fin 2) 𝕜) := by
  let J := haarDescendedBanachPair β μ M E
  let inc := WeightedHaarCrossedProduct.weightInclusion (α := α) (μ := μ) (haarCommutatorLength_le (L := L) M)
  let b := inc a
  have hb : b * b = b := (map_mul inc a a).symm.trans (congrArg inc ha)
  let e := P.haarSourceModuleOperator μ M b
  let F := haarModuleOperator (β := β) μ M T hT
  let u' := haarModuleOperator (β := β) μ M u.operator u.isModuleOperator
  let v' := haarModuleOperator (β := β) μ M v.operator v.isModuleOperator
  have huidem : u' * u' = u' := by
    dsimp only [u']
    rw [haarModuleOperator_mul]
    apply Subtype.ext
    apply J.operatorComponents_injective
    exact congrArg (haarDescendedBanachOperator β μ M E) hu
  have hvidem : v' * v' = v' := by
    dsimp only [v']
    rw [haarModuleOperator_mul]
    apply Subtype.ext
    apply J.operatorComponents_injective
    exact congrArg (haarDescendedBanachOperator β μ M E) hv
  have hgrade (w : P.InvariantModuleOperator) :
      e * haarModuleOperator (β := β) μ M w.operator w.isModuleOperator =
        haarModuleOperator (β := β) μ M w.operator w.isModuleOperator * e := by
    apply Subtype.ext
    apply J.operatorComponents_injective
    exact (P.haarCommute_of_invariant μ M w.operator w.source_commutes w.left_action_commutes w.right_action_commutes b).symm
  have huOdd : u' * F = F * v' := by
    dsimp only [u', v', F]
    rw [haarModuleOperator_mul, haarModuleOperator_mul]
    apply Subtype.ext
    apply J.operatorComponents_injective
    exact congrArg (haarDescendedBanachOperator β μ M E) huT
  have hvOdd : v' * F = F * u' := by
    dsimp only [u', v', F]
    rw [haarModuleOperator_mul, haarModuleOperator_mul]
    apply Subtype.ext
    apply J.operatorComponents_injective
    exact congrArg (haarDescendedBanachOperator β μ M E) hvT
  have hcomm : e * F - F * e ∈ J.compactOperatorIdeal.asIdeal := by
    apply TwoSidedIdeal.mem_asIdeal.mpr
    apply (J.mem_compactOperatorIdeal _).mpr
    change composeOperator (P.haarPairedRepresentation μ M b) (haarDescendedBanachOperator β μ M E T) -
      composeOperator (haarDescendedBanachOperator β μ M E T) (P.haarPairedRepresentation μ M b) ∈ J.compactOperators
    simpa only [neg_sub] using J.compactOperators.neg_mem (P.haarPairedCommutator_mem_compact μ M hc a)
  have hsq' : (F * F - 1) * e ∈ J.compactOperatorIdeal.asIdeal :=
    TwoSidedIdeal.mem_asIdeal.mpr ((J.mem_compactOperatorIdeal _).mpr (P.haarSquareDefect_mem_compact μ M T hsq b))
  exact gradedFredholmCornerProjection J.compactOperatorIdeal.asIdeal e F u' v'
    (P.haarSourceModuleOperator_idem μ M b hb) huidem hvidem (hgrade u) (hgrade v) huOdd hvOdd hcomm hsq'

theorem haarGradedFredholmProjection_isReference (M : ContinuousLength G) {T : E.Operator}
    (hT : E.IsModuleOperator T) (hc : P.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator a) ∈ E.compactOperators)
    (u v : P.InvariantModuleOperator)
    (hu : composeOperator u.operator u.operator = u.operator)
    (hv : composeOperator v.operator v.operator = v.operator)
    (huT : composeOperator u.operator T = composeOperator T v.operator)
    (hvT : composeOperator v.operator T = composeOperator T u.operator)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) (ha : a * a = a)
    (hComm : ∀ b, composeOperator T (P.sourceOperator b) = composeOperator (P.sourceOperator b) T)
    (hEquiv : ∀ g b, composeOperator (P.group.translate g T - T) (P.sourceOperator b) = 0)
    (hSq : ∀ b, composeOperator (composeOperator T T -
        (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right))
        (P.sourceOperator b) = 0) :
    NormalizedIdealProjection.IsReference _ (P.haarGradedFredholmProjection μ M hT hc hsq u v hu hv huT hvT a ha) := by
  let J := haarDescendedBanachPair β μ M E
  let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
  let R := P.haarPairedRepresentation μ M b
  let S := haarDescendedBanachOperator β μ M E T
  let e := P.haarSourceModuleOperator μ M b
  let F := haarModuleOperator (β := β) μ M T hT
  have hcom : e * F = F * e := by
    apply Subtype.ext
    apply J.operatorComponents_injective
    change composeOperator R S = composeOperator S R
    exact (sub_eq_zero.mp (P.haarPairedCommutator_eq_zero μ M hc hComm hEquiv a)).symm
  have hsq' : (F * F) * e = e := by
    apply Subtype.ext
    apply J.operatorComponents_injective
    change composeOperator (composeOperator S S) R = R
    have h := P.haarSquareDefect_eq_zero μ M T hSq b
    change composeOperator (composeOperator S S -
      (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right)) R = 0 at h
    change (composeOperatorRight R) (composeOperator S S -
      (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right)) = 0 at h
    rw [map_sub] at h
    have hId : composeOperator (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right) R = R := by
      apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;> rfl
    change composeOperator (composeOperator S S) R -
      composeOperator (ContinuousLinearMap.id 𝕜 J.Left, ContinuousLinearMap.id 𝕜 J.Right) R = 0 at h
    rw [hId] at h
    exact sub_eq_zero.mp h
  unfold NormalizedIdealProjection.IsReference haarGradedFredholmProjection
  exact gradedFredholmCornerProjection_eq_reference _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcom hsq'

end Bost.LocallyCompact.WeightedPairedCovariance

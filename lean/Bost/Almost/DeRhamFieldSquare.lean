module

public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamFieldRankOne
public import Bost.Almost.GraphContractionHomotopy

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap MulOpposite
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}

omit [T2Space Z] in
theorem OperatorFamily.eq_fiber_of_right (A B : P.OperatorFamily) (z : Z)
    (hsep : ∀ y : P.L.Fiber z, (∀ x, P.pair z y x = 0) → y = 0)
    (h : (A.fiber z).2 = (B.fiber z).2) : A.fiber z = B.fiber z := by
  refine Prod.ext (ContinuousLinearMap.ext (fun y => ?_)) h
  apply sub_eq_zero.mp
  apply hsep
  intro x
  change (P.fiberPair z).pairing (_ - _) x = 0
  rw [map_sub,_root_.sub_apply,(A.module_fiber z).pairing,(B.module_fiber z).pairing,h,sub_self]

omit [T2Space Z] in
theorem OperatorFamily.normalizedContraction_square (D J : P.OperatorFamily)
    (hD : composeOperator D.sectionOp D.sectionOp = 0)
    (hcomp : ((OperatorFamily.id.sub (D.comp J)).sub (J.comp D)).sectionOp ∈
      P.toBanachPair.compactOperators) :
    let T := (D.add (J.comp (D.comp J))).sectionOp
    composeOperator T T-operatorId P.toBanachPair ∈ P.toBanachPair.compactOperators := by
  let E := P.toBanachPair
  let d : E.moduleOperatorAlgebra := E.moduleOperator D.sectionOp (D.evaluates.moduleOperator D.module_fiber)
  let j : E.moduleOperatorAlgebra := E.moduleOperator J.sectionOp (J.evaluates.moduleOperator J.module_fiber)
  have hd : d*d=0 := by
    apply Subtype.ext
    apply E.operatorComponents_injective
    exact hD
  have he : E.operatorComponents (contractionDefect d j).val ∈ E.compactOperators := hcomp
  let R := E.operatorComponents (contractionDefect d j).val
  have hdj : E.IsModuleOperator (E.operatorComponents (d*j).val) := (d*j).property
  have hjd : E.IsModuleOperator (E.operatorComponents (j*d).val) := (j*d).property
  have hj : E.IsModuleOperator (E.operatorComponents j.val) := j.property
  have hf := congrArg (fun U : E.moduleOperatorAlgebra => E.operatorComponents U.val)
    (normalizedContraction_square_defect d j hd)
  change composeOperator (D.add (J.comp (D.comp J))).sectionOp (D.add (J.comp (D.comp J))).sectionOp -
    operatorId E = _ at hf
  dsimp only
  rw [hf]
  change -R-composeOperator R (E.operatorComponents (d*j).val)-
    composeOperator (E.operatorComponents (j*d).val) R+
    composeOperator (composeOperator (E.operatorComponents j.val)
      (composeOperator R (E.operatorComponents (d*j).val)-composeOperator (E.operatorComponents (d*j).val) R))
      (E.operatorComponents j.val) ∈ E.compactOperators
  have hRdj := compose_compact_right hdj he
  have hdjR := compose_compact_left hdj he
  have hjdR := compose_compact_left hjd he
  have hR' := E.compactOperators.sub_mem hRdj hdjR
  exact E.compactOperators.add_mem (E.compactOperators.sub_mem
    (E.compactOperators.sub_mem (E.compactOperators.neg_mem he) hRdj) hjdR)
    (compose_compact_right hj (compose_compact_left hj hR'))

end Bost.Lafforgue.FieldPair

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

theorem one_sub_anticommutator {R : Type*} [Ring R] (d j p : R) (h : d*j+j*d = 1-p) : 1-d*j-j*d = p := by
  rw [sub_sub,h,sub_sub_cancel]

local instance expLeftSquare : ∀ z, Fact (1 ≤ ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expMixedSquare : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local instance expPairSquare : ∀ z, (ENNReal.ofReal ((leftJRightWeight t p hp1 z).2.val)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "hG" z => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation "P" => FieldPair.OperatorFamily.sub (FieldPair.OperatorFamily.sub FieldPair.OperatorFamily.id (FieldPair.OperatorFamily.comp D J)) (FieldPair.OperatorFamily.comp J D)

omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamField_left_separates (z : Z) (y : (F).L.Fiber z)
    (h : ∀ x, (F).pair z y x = 0) : y = 0 :=
  C.plainGraph_pair_left_separates (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top y h

omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamField_right_separates (z : Z) (x : (F).R.Fiber z)
    (h : ∀ y, (F).pair z y x = 0) : x = 0 :=
  C.plainGraph_pair_right_separates (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top x h

omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamChainField_left_dense (z : Z) : DenseRange ((F).L.emb z) :=
  C.testDualGraphEmb_dense_all (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamChainField_right_dense (z : Z) : DenseRange ((F).R.emb z) := C.testFormGraphEmb_dense

theorem deRhamFieldSquare_differential :
    composeOperator (D).sectionOp (D).sectionOp = 0 := by
  let I₀ : (F).OperatorFamily := FieldPair.OperatorFamily.id
  let Z₀ := I₀.sub I₀
  have he : ((D).comp D).sectionOp = Z₀.sectionOp := by
    apply ((D).comp D).evaluates.eq Z₀.evaluates
    intro z
    have hDr := C.deRhamFieldCorrectedDifferential_right t a p q ht ha hp hq hp1 hq1 z
    refine ((D).comp D).eq_fiber_of_right Z₀ z
      (C.deRhamField_left_separates t p q ht hp hq hp1 hq1 z) ?_
    change ((D).fiber z).2*((D).fiber z).2 = 1-1
    rw [hDr,sub_self]
    exact C.deRhamCorrectedD_square ENNReal.ofReal_ne_top (a z) n (hG z)
  change composeOperator (D).sectionOp (D).sectionOp = I₀.sectionOp-I₀.sectionOp at he
  simpa only [sub_self] using he

theorem deRhamFieldCohomologyProjection_right (z : Z) :
    ((P).fiber z).2 = C.deRhamCorrectedP ENNReal.ofReal_ne_top (a z) n (hG z) (hz z) := by
  change 1-((D).fiber z).2*((J).fiber z).2-((J).fiber z).2*((D).fiber z).2 = _
  exact (congrArg₂ (fun u v => 1-u*v-v*u) (C.deRhamFieldCorrectedDifferential_right t a p q ht ha hp hq hp1 hq1 z)
    (C.deRhamFieldCorrectedContraction_right t a p q ht ha hp hq hp1 hq1 hz z)).trans
    (one_sub_anticommutator _ _ _ (C.deRhamCorrectedJ_chain ENNReal.ofReal_ne_top (a z) n (hG z) (hz z)))

theorem deRhamFieldCohomologyProjection_compact :
    (P).sectionOp ∈ (F).toBanachPair.compactOperators := by
  refine (P).compact_of_rankOne (C.deRhamField_left_separates t p q ht hp hq hp1 hq1) ?_ ?_
  · intro z
    refine (P).rankOne_sections (C.deRhamChainField_left_dense t p q ht hp hq hp1 hq1)
      (C.deRhamChainField_right_dense t p q ht hp hq hp1 hq1) z
      (C.deRhamField_right_separates t p q ht hp hq hp1 hq1 z) ?_
    rw [C.deRhamFieldCohomologyProjection_right t a p q ht ha hp hq hp1 hq1 hz z]
    exact C.deRhamCorrectedP_ne_zero ENNReal.ofReal_ne_top (a z) n (hG z) (hz z)
  · intro z
    obtain ⟨e,ℓ,h⟩ := C.deRhamCorrectedP_rankOne ENNReal.ofReal_ne_top (a z) n (hG z) (hz z)
    exact ⟨e,ℓ,fun x => (congrArg (fun T => T x)
      (C.deRhamFieldCohomologyProjection_right t a p q ht ha hp hq hp1 hq1 hz z)).trans (h x)⟩

theorem deRhamFieldSquare_compact :
    let T := C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
    composeOperator T.sectionOp T.sectionOp-operatorId (F).toBanachPair ∈ (F).toBanachPair.compactOperators :=
  (D).normalizedContraction_square J (C.deRhamFieldSquare_differential t a p q ht ha hp hq hp1 hq1)
    (C.deRhamFieldCohomologyProjection_compact t a p q ht ha hp hq hp1 hq1 hz)

end Bost.Lafforgue.Chart

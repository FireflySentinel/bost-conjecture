module

public import Bost.Criterion.Haar.RealReducedCoproductStages

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Topology Bost.Analytic
open scoped Classical CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK LocallyCompact Statement Analytic

universe u v

set_option backward.isDefEq.respectTransparency false

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {ι : Type} [Countable ι] (X : ι → Obj.{u} ℝ G)

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

attribute [local instance] coefficientSumReal coefficientSumRealTower
  coefficientSumRealMulTower coefficientSumRealMulComm

local notation "O" => KK.Coproduct.obj X
local notation "α" => (fun i => GAlgebra.action (Obj.alg (X i)))
local notation "Red" => Reduced μ (Obj.alg O)
local notation:max "RedCoeff" i:arg => Reduced μ (Obj.alg (X i))
local notation "cmp" => toReduced μ (Obj.alg O)
local notation:max "cmpCoeff" i:arg => (toReduced μ (Obj.alg (X i)))

def realReducedEval (i : ι) : Red →ₙₐ[ℝ] RedCoeff i :=
  regularReducedCrossed μ (KK.Coproduct.πHom X i)

def realReducedInsert (i : ι) : RedCoeff i →ₙₐ[ℝ] Red :=
  regularReducedCrossed μ (KK.Coproduct.ιHom X i)

theorem continuous_realReducedEval (i : ι) : Continuous (realReducedEval μ X i) :=
  continuous_regularReducedCrossed μ (KK.Coproduct.πHom X i)

theorem continuous_realReducedInsert (i : ι) : Continuous (realReducedInsert μ X i) :=
  continuous_regularReducedCrossed μ (KK.Coproduct.ιHom X i)

omit [InnerRegular μ] in
private theorem crossed_eval (i : ι) (a : GAlgebra.Crossed μ (O).alg) :
    crossed μ (KK.Coproduct.πHom X i) a = haarC0Eval (α) μ i a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (KK.Coproduct.πHom X i) a, haarC0Eval_ae (α) μ i a] with g h₁ h₂
  exact h₁.trans h₂.symm

omit [InnerRegular μ] in
private theorem crossed_insert (i : ι) (a : GAlgebra.Crossed μ (X i).alg) :
    crossed μ (KK.Coproduct.ιHom X i) a = haarC0Insert (α) μ i a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (KK.Coproduct.ιHom X i) a, haarC0Insert_ae (α) μ i a] with g h₁ h₂
  exact h₁.trans h₂.symm

theorem realReducedEval_apply (i : ι) (x : GAlgebra.Crossed μ (O).alg) :
    realReducedEval μ X i (cmp x) = cmpCoeff i (haarC0Eval (α) μ i x) :=
  (regularReducedCrossed_apply μ (KK.Coproduct.πHom X i) x).trans (congrArg (cmpCoeff i) (crossed_eval μ X i x))

theorem realReducedInsert_apply (i : ι) (x : GAlgebra.Crossed μ (X i).alg) :
    realReducedInsert μ X i (cmpCoeff i x) = cmp (haarC0Insert (α) μ i x) :=
  (regularReducedCrossed_apply μ (KK.Coproduct.ιHom X i) x).trans (congrArg cmp (crossed_insert μ X i x))

@[simp] theorem realReducedEval_insert (i : ι) (x : RedCoeff i) :
    realReducedEval μ X i (realReducedInsert μ X i x) = x := by
  have he : (realReducedEval μ X i) ∘ (realReducedInsert μ X i) = id := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_realReducedEval μ X i).comp (continuous_realReducedInsert μ X i)) continuous_id ?_
    funext a
    change realReducedEval μ X i (realReducedInsert μ X i (cmpCoeff i a)) = cmpCoeff i a
    exact (congrArg (realReducedEval μ X i) (realReducedInsert_apply μ X i a)).trans
      ((realReducedEval_apply μ X i (haarC0Insert (α) μ i a)).trans
        (congrArg (cmpCoeff i) (haarC0Eval_insert (α) μ i a)))
  exact congrFun he x

theorem realReducedEval_insert_of_ne {i k : ι} (hki : k ≠ i) (x : RedCoeff i) :
    realReducedEval μ X k (realReducedInsert μ X i x) = 0 := by
  have he : (realReducedEval μ X k) ∘ (realReducedInsert μ X i) = fun _ => 0 := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_realReducedEval μ X k).comp (continuous_realReducedInsert μ X i)) continuous_const ?_
    funext a
    change realReducedEval μ X k (realReducedInsert μ X i (cmpCoeff i a)) = 0
    exact (congrArg (realReducedEval μ X k) (realReducedInsert_apply μ X i a)).trans
      ((realReducedEval_apply μ X k (haarC0Insert (α) μ i a)).trans
        ((congrArg (cmpCoeff k) (haarC0Eval_insert_of_ne (α) μ hki a)).trans (map_zero (cmpCoeff k))))
  exact congrFun he x

theorem realReducedInsert_mem_stage {s : Finset ι} {i : ι} (hi : i ∈ s) (x : RedCoeff i) :
    realReducedInsert μ X i x ∈ realReducedStage μ X s := by
  apply (mem_realReducedStage_iff μ X s _).2
  have he : (fun y : RedCoeff i => realReducedTruncate μ X s (realReducedInsert μ X i y)) =
      (fun y : RedCoeff i => realReducedInsert μ X i y) := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_realReducedTruncate μ X s).comp (continuous_realReducedInsert μ X i))
      (continuous_realReducedInsert μ X i) ?_
    funext a
    change realReducedTruncate μ X s (realReducedInsert μ X i (cmpCoeff i a)) =
      realReducedInsert μ X i (cmpCoeff i a)
    exact (congrArg (realReducedTruncate μ X s) (realReducedInsert_apply μ X i a)).trans
      ((realReducedTruncate_apply μ X s (haarC0Insert (α) μ i a)).trans
        ((congrArg cmp ((mem_haarC0Stage_iff (α) μ s _).1 (haarC0Insert_mem_stage (α) μ hi a))).trans
          (realReducedInsert_apply μ X i a).symm))
  exact congrFun he x

local notation:max "Stage" s:arg => (realReducedStage μ X s)
abbrev realReducedCoordinates (s : Finset ι) := ∀ i : ↥s, RedCoeff i.val
local notation:max "Coords" s:arg => realReducedCoordinates μ X s

theorem realReducedEval_stage_eq_zero {s : Finset ι} {i : ι} (hi : i ∉ s) (x : Stage s) :
    realReducedEval μ X i x.val = 0 := by
  have he : (fun y : Stage s => realReducedEval μ X i y.val) = fun _ => 0 := by
    refine (denseRange_realReducedStageCompare μ X s).equalizer
      ((continuous_realReducedEval μ X i).comp continuous_subtype_val) continuous_const ?_
    funext y
    change realReducedEval μ X i (cmp y.val) = 0
    exact (realReducedEval_apply μ X i y.val).trans
      ((congrArg (cmpCoeff i) (haarC0Eval_stage_eq_zero (α) μ hi y)).trans (map_zero (cmpCoeff i)))
  exact congrFun he x

theorem realReducedStage_eq_sum (s : Finset ι) (x : Stage s) :
    x.val = ∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val x.val) := by
  have he : (Subtype.val : Stage s → Red) =
      fun x => ∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val x.val) := by
    refine (denseRange_realReducedStageCompare μ X s).equalizer continuous_subtype_val
      (continuous_finsetSum _ (fun i _ => (continuous_realReducedInsert μ X i.val).comp
        ((continuous_realReducedEval μ X i.val).comp continuous_subtype_val))) ?_
    funext y
    change cmp y.val = ∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val (cmp y.val))
    have he :
        (∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val (cmp y.val))) =
          ∑ i : ↥s, cmp (haarC0Insert (α) μ i.val (haarC0Eval (α) μ i.val y.val)) :=
      Finset.sum_congr rfl fun i _ =>
        (congrArg (realReducedInsert μ X i.val) (realReducedEval_apply μ X i.val y.val)).trans
          (realReducedInsert_apply μ X i.val (haarC0Eval (α) μ i.val y.val))
    exact ((congrArg cmp (haarC0Stage_eq_sum (α) μ s y)).trans (map_sum cmp _ _)).trans he.symm
  exact congrFun he x

def realReducedStageToProduct (s : Finset ι) : Stage s →ₙₐ[ℝ] Coords s where
  toFun x i := realReducedEval μ X i.val x.val
  map_zero' := funext fun i => map_zero (realReducedEval μ X i.val)
  map_add' x y := funext fun i => map_add (realReducedEval μ X i.val) x.val y.val
  map_mul' x y := funext fun i => map_mul (realReducedEval μ X i.val) x.val y.val
  map_smul' r x := funext fun i => map_smul (realReducedEval μ X i.val) r x.val

theorem continuous_realReducedStageToProduct (s : Finset ι) : Continuous (realReducedStageToProduct μ X s) :=
  continuous_pi fun i => (continuous_realReducedEval μ X i.val).comp continuous_subtype_val

theorem realReducedStageToProduct_injective (s : Finset ι) : Function.Injective (realReducedStageToProduct μ X s) := by
  intro x y hxy
  apply Subtype.ext
  have hsum :
      (∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val x.val)) =
        ∑ i : ↥s, realReducedInsert μ X i.val (realReducedEval μ X i.val y.val) :=
    Finset.sum_congr rfl (fun i _ => congrArg (realReducedInsert μ X i.val)
      (congrArg (fun z : Coords s => z i) hxy))
  exact (realReducedStage_eq_sum μ X s x).trans (hsum.trans (realReducedStage_eq_sum μ X s y).symm)

def realReducedStageFromCoordinates (s : Finset ι) (x : Coords s) : Stage s :=
  ⟨∑ i : ↥s, realReducedInsert μ X i.val (x i),
    (realReducedStage μ X s).sum_mem (fun i _ => realReducedInsert_mem_stage μ X i.property (x i))⟩

theorem realReducedStageToProduct_rightInverse (s : Finset ι) :
    Function.RightInverse (realReducedStageFromCoordinates μ X s) (realReducedStageToProduct μ X s) := by
  intro x
  funext k
  change realReducedEval μ X k.val (∑ i : ↥s, realReducedInsert μ X i.val (x i)) = x k
  rw [_root_.map_sum, Finset.sum_eq_single k]
  · exact realReducedEval_insert μ X k.val (x k)
  · intro i _ hik
    exact realReducedEval_insert_of_ne μ X (fun h => hik (Subtype.ext h.symm)) (x i)
  · exact fun h => (h (Finset.mem_univ k)).elim

def realReducedStageOfProduct (s : Finset ι) : Coords s →ₙₐ[ℝ] Stage s :=
  (realReducedStageToProduct μ X s).inverse (realReducedStageFromCoordinates μ X s)
    (fun x => realReducedStageToProduct_injective μ X s
      (realReducedStageToProduct_rightInverse μ X s (realReducedStageToProduct μ X s x)))
    (realReducedStageToProduct_rightInverse μ X s)

theorem continuous_realReducedStageOfProduct (s : Finset ι) : Continuous (realReducedStageOfProduct μ X s) :=
  (continuous_finsetSum _ (fun i _ => (continuous_realReducedInsert μ X i.val).comp (continuous_apply i))).subtype_mk _

theorem realReducedStageToProduct_isEmbedding (s : Finset ι) :
    Topology.IsEmbedding (realReducedStageToProduct μ X s) :=
  (show Function.LeftInverse (realReducedStageOfProduct μ X s) (realReducedStageToProduct μ X s) from
    fun x => realReducedStageToProduct_injective μ X s
      (realReducedStageToProduct_rightInverse μ X s (realReducedStageToProduct μ X s x))).isEmbedding
        (continuous_realReducedStageOfProduct μ X s) (continuous_realReducedStageToProduct μ X s)

end Bost.Criterion.Haar

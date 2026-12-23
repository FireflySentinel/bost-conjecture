module

public import Bost.Criterion.Haar.ComplexRegularCoproductStages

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
  {ι : Type} [Countable ι] (X : ι → Obj.{u} ℂ G)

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

def complexRegularReducedEval (i : ι) : Red →ₙₐ[ℂ] RedCoeff i :=
  regularReducedCrossed μ (KK.Coproduct.πHom X i)

def complexRegularReducedInsert (i : ι) : RedCoeff i →ₙₐ[ℂ] Red :=
  regularReducedCrossed μ (KK.Coproduct.ιHom X i)

theorem continuous_complexRegularReducedEval (i : ι) : Continuous (complexRegularReducedEval μ X i) :=
  continuous_regularReducedCrossed μ (KK.Coproduct.πHom X i)

theorem continuous_complexRegularReducedInsert (i : ι) : Continuous (complexRegularReducedInsert μ X i) :=
  continuous_regularReducedCrossed μ (KK.Coproduct.ιHom X i)

omit [T2Space G] [InnerRegular μ] in
private theorem crossed_eval (i : ι) (a : GAlgebra.Crossed μ (O).alg) :
    crossed μ (KK.Coproduct.πHom X i) a = haarC0Eval (α) μ i a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (KK.Coproduct.πHom X i) a, haarC0Eval_ae (α) μ i a] with g h₁ h₂
  exact h₁.trans h₂.symm

omit [T2Space G] [InnerRegular μ] in
private theorem crossed_insert (i : ι) (a : GAlgebra.Crossed μ (X i).alg) :
    crossed μ (KK.Coproduct.ιHom X i) a = haarC0Insert (α) μ i a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (KK.Coproduct.ιHom X i) a, haarC0Insert_ae (α) μ i a] with g h₁ h₂
  exact h₁.trans h₂.symm

theorem complexRegularReducedEval_apply (i : ι) (x : GAlgebra.Crossed μ (O).alg) :
    complexRegularReducedEval μ X i (cmp x) = cmpCoeff i (haarC0Eval (α) μ i x) :=
  (regularReducedCrossed_apply μ (KK.Coproduct.πHom X i) x).trans (congrArg (cmpCoeff i) (crossed_eval μ X i x))

theorem complexRegularReducedInsert_apply (i : ι) (x : GAlgebra.Crossed μ (X i).alg) :
    complexRegularReducedInsert μ X i (cmpCoeff i x) = cmp (haarC0Insert (α) μ i x) :=
  (regularReducedCrossed_apply μ (KK.Coproduct.ιHom X i) x).trans (congrArg cmp (crossed_insert μ X i x))

@[simp] theorem complexRegularReducedEval_insert (i : ι) (x : RedCoeff i) :
    complexRegularReducedEval μ X i (complexRegularReducedInsert μ X i x) = x := by
  have he : (complexRegularReducedEval μ X i) ∘ (complexRegularReducedInsert μ X i) = id := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_complexRegularReducedEval μ X i).comp (continuous_complexRegularReducedInsert μ X i)) continuous_id ?_
    funext a
    change complexRegularReducedEval μ X i (complexRegularReducedInsert μ X i (cmpCoeff i a)) = cmpCoeff i a
    exact (congrArg (complexRegularReducedEval μ X i) (complexRegularReducedInsert_apply μ X i a)).trans
      ((complexRegularReducedEval_apply μ X i (haarC0Insert (α) μ i a)).trans
        (congrArg (cmpCoeff i) (haarC0Eval_insert (α) μ i a)))
  exact congrFun he x

theorem complexRegularReducedEval_insert_of_ne {i k : ι} (hki : k ≠ i) (x : RedCoeff i) :
    complexRegularReducedEval μ X k (complexRegularReducedInsert μ X i x) = 0 := by
  have he : (complexRegularReducedEval μ X k) ∘ (complexRegularReducedInsert μ X i) = fun _ => 0 := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_complexRegularReducedEval μ X k).comp (continuous_complexRegularReducedInsert μ X i)) continuous_const ?_
    funext a
    change complexRegularReducedEval μ X k (complexRegularReducedInsert μ X i (cmpCoeff i a)) = 0
    exact (congrArg (complexRegularReducedEval μ X k) (complexRegularReducedInsert_apply μ X i a)).trans
      ((complexRegularReducedEval_apply μ X k (haarC0Insert (α) μ i a)).trans
        ((congrArg (cmpCoeff k) (haarC0Eval_insert_of_ne (α) μ hki a)).trans (map_zero (cmpCoeff k))))
  exact congrFun he x

theorem complexRegularReducedInsert_mem_stage {s : Finset ι} {i : ι} (hi : i ∈ s) (x : RedCoeff i) :
    complexRegularReducedInsert μ X i x ∈ complexRegularReducedStage μ X s := by
  apply (mem_complexRegularReducedStage_iff μ X s _).2
  have he : (fun y : RedCoeff i => complexRegularReducedTruncate μ X s (complexRegularReducedInsert μ X i y)) =
      (fun y : RedCoeff i => complexRegularReducedInsert μ X i y) := by
    refine (denseRange_toReduced μ (X i).alg).equalizer
      ((continuous_complexRegularReducedTruncate μ X s).comp (continuous_complexRegularReducedInsert μ X i))
      (continuous_complexRegularReducedInsert μ X i) ?_
    funext a
    change complexRegularReducedTruncate μ X s (complexRegularReducedInsert μ X i (cmpCoeff i a)) =
      complexRegularReducedInsert μ X i (cmpCoeff i a)
    exact (congrArg (complexRegularReducedTruncate μ X s) (complexRegularReducedInsert_apply μ X i a)).trans
      ((complexRegularReducedTruncate_apply μ X s (haarC0Insert (α) μ i a)).trans
        ((congrArg cmp ((mem_haarC0Stage_iff (α) μ s _).1 (haarC0Insert_mem_stage (α) μ hi a))).trans
          (complexRegularReducedInsert_apply μ X i a).symm))
  exact congrFun he x

local notation:max "Stage" s:arg => (complexRegularReducedStage μ X s)
abbrev complexRegularReducedCoordinates (s : Finset ι) := ∀ i : ↥s, RedCoeff i.val
local notation:max "Coords" s:arg => complexRegularReducedCoordinates μ X s

theorem complexRegularReducedEval_stage_eq_zero {s : Finset ι} {i : ι} (hi : i ∉ s) (x : Stage s) :
    complexRegularReducedEval μ X i x.val = 0 := by
  have he : (fun y : Stage s => complexRegularReducedEval μ X i y.val) = fun _ => 0 := by
    refine (denseRange_complexRegularReducedStageCompare μ X s).equalizer
      ((continuous_complexRegularReducedEval μ X i).comp continuous_subtype_val) continuous_const ?_
    funext y
    change complexRegularReducedEval μ X i (cmp y.val) = 0
    exact (complexRegularReducedEval_apply μ X i y.val).trans
      ((congrArg (cmpCoeff i) (haarC0Eval_stage_eq_zero (α) μ hi y)).trans (map_zero (cmpCoeff i)))
  exact congrFun he x

theorem complexRegularReducedStage_eq_sum (s : Finset ι) (x : Stage s) :
    x.val = ∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val x.val) := by
  have he : (Subtype.val : Stage s → Red) =
      fun x => ∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val x.val) := by
    refine (denseRange_complexRegularReducedStageCompare μ X s).equalizer continuous_subtype_val
      (continuous_finsetSum _ (fun i _ => (continuous_complexRegularReducedInsert μ X i.val).comp
        ((continuous_complexRegularReducedEval μ X i.val).comp continuous_subtype_val))) ?_
    funext y
    change cmp y.val = ∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val (cmp y.val))
    have he :
        (∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val (cmp y.val))) =
          ∑ i : ↥s, cmp (haarC0Insert (α) μ i.val (haarC0Eval (α) μ i.val y.val)) :=
      Finset.sum_congr rfl fun i _ =>
        (congrArg (complexRegularReducedInsert μ X i.val) (complexRegularReducedEval_apply μ X i.val y.val)).trans
          (complexRegularReducedInsert_apply μ X i.val (haarC0Eval (α) μ i.val y.val))
    exact ((congrArg cmp (haarC0Stage_eq_sum (α) μ s y)).trans (map_sum cmp _ _)).trans he.symm
  exact congrFun he x

def complexRegularReducedStageToProduct (s : Finset ι) : Stage s →ₙₐ[ℂ] Coords s where
  toFun x i := complexRegularReducedEval μ X i.val x.val
  map_zero' := funext fun i => map_zero (complexRegularReducedEval μ X i.val)
  map_add' x y := funext fun i => map_add (complexRegularReducedEval μ X i.val) x.val y.val
  map_mul' x y := funext fun i => map_mul (complexRegularReducedEval μ X i.val) x.val y.val
  map_smul' r x := funext fun i => map_smul (complexRegularReducedEval μ X i.val) r x.val

theorem continuous_complexRegularReducedStageToProduct (s : Finset ι) : Continuous (complexRegularReducedStageToProduct μ X s) :=
  continuous_pi fun i => (continuous_complexRegularReducedEval μ X i.val).comp continuous_subtype_val

theorem complexRegularReducedStageToProduct_injective (s : Finset ι) : Function.Injective (complexRegularReducedStageToProduct μ X s) := by
  intro x y hxy
  apply Subtype.ext
  have hsum :
      (∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val x.val)) =
        ∑ i : ↥s, complexRegularReducedInsert μ X i.val (complexRegularReducedEval μ X i.val y.val) :=
    Finset.sum_congr rfl (fun i _ => congrArg (complexRegularReducedInsert μ X i.val)
      (congrArg (fun z : Coords s => z i) hxy))
  exact (complexRegularReducedStage_eq_sum μ X s x).trans (hsum.trans (complexRegularReducedStage_eq_sum μ X s y).symm)

def complexRegularReducedStageFromCoordinates (s : Finset ι) (x : Coords s) : Stage s :=
  ⟨∑ i : ↥s, complexRegularReducedInsert μ X i.val (x i),
    (complexRegularReducedStage μ X s).sum_mem (fun i _ => complexRegularReducedInsert_mem_stage μ X i.property (x i))⟩

theorem complexRegularReducedStageToProduct_rightInverse (s : Finset ι) :
    Function.RightInverse (complexRegularReducedStageFromCoordinates μ X s) (complexRegularReducedStageToProduct μ X s) := by
  intro x
  funext k
  change complexRegularReducedEval μ X k.val (∑ i : ↥s, complexRegularReducedInsert μ X i.val (x i)) = x k
  rw [_root_.map_sum, Finset.sum_eq_single k]
  · exact complexRegularReducedEval_insert μ X k.val (x k)
  · intro i _ hik
    exact complexRegularReducedEval_insert_of_ne μ X (fun h => hik (Subtype.ext h.symm)) (x i)
  · exact fun h => (h (Finset.mem_univ k)).elim

def complexRegularReducedStageOfProduct (s : Finset ι) : Coords s →ₙₐ[ℂ] Stage s :=
  (complexRegularReducedStageToProduct μ X s).inverse (complexRegularReducedStageFromCoordinates μ X s)
    (fun x => complexRegularReducedStageToProduct_injective μ X s
      (complexRegularReducedStageToProduct_rightInverse μ X s (complexRegularReducedStageToProduct μ X s x)))
    (complexRegularReducedStageToProduct_rightInverse μ X s)

theorem continuous_complexRegularReducedStageOfProduct (s : Finset ι) : Continuous (complexRegularReducedStageOfProduct μ X s) :=
  (continuous_finsetSum _ (fun i _ => (continuous_complexRegularReducedInsert μ X i.val).comp (continuous_apply i))).subtype_mk _

theorem complexRegularReducedStageToProduct_isEmbedding (s : Finset ι) :
    Topology.IsEmbedding (complexRegularReducedStageToProduct μ X s) :=
  (show Function.LeftInverse (complexRegularReducedStageOfProduct μ X s) (complexRegularReducedStageToProduct μ X s) from
    fun x => complexRegularReducedStageToProduct_injective μ X s
      (complexRegularReducedStageToProduct_rightInverse μ X s (complexRegularReducedStageToProduct μ X s x))).isEmbedding
        (continuous_complexRegularReducedStageOfProduct μ X s) (continuous_complexRegularReducedStageToProduct μ X s)

end Bost.Criterion.Haar

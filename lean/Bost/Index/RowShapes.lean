module

public import Bost.Index.RowChart
public import Bost.Index.KernelComparison
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section
open Set MeasureTheory Metric

namespace Bost.Index

open Bost.LocallyCompact Timeline

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  [Countable X] [DecidableEq X] [DiscreteTopology X] {o : X}

def shapeKey (y : RowIndex o) : List X × Finset ℤ := (rowLabelKey y,rowMarks y)

omit [MetricSpace X] [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem measurable_shapeKey :
    letI : MeasurableSpace (List X) := ⊤
    Measurable (shapeKey (o := o)) := by
  let : MeasurableSpace (List X) := ⊤
  exact measurable_rowLabelKey.prodMk measurable_rowMarks

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem variation_eq_of_labelKey {y y' : RowIndex o} (h : rowLabelKey y = rowLabelKey y') :
    coordinateVariation o y.val.1.val = coordinateVariation o y'.val.1.val := by
  let : Inhabited X := ⟨o⟩
  have he (z : RowIndex o) : coordinateVariation o z.val.1.val =
      variationBetween (rowLabelKey z).head! o (rowLabelKey z).tail := by
    simp only [rowLabelKey,List.ofFn_succ,List.head!_cons,List.tail_cons]
    rfl
  rw [he,he,h]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
theorem sameChart_of_key {y y' : RowIndex o} (h : shapeKey y = shapeKey y') : SameChart y y' :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h, variation_eq_of_labelKey (congrArg Prod.fst h)⟩

omit [DecidableEq X] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DiscreteTopology X] in
theorem rowLabel_mem_ball {y : RowIndex o} {R : ℝ} (hR : coordinateVariation o y.val.1.val ≤ R)
    (i : Fin (rowLength y+1)) : rowInitial y i ∈ closedBall o R := by
  let w := decodeWindow y.val.1.val
  have hV : windowVariation o w ≤ R := by
    rw [← coordinateVariation_windowCoordinates,windowCoordinates_decodeWindow o y.val.1.property]
    exact hR
  apply label_mem_closedBall_of_windowVariation_le o w hV
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl rfl
  · right
    change (y.val.1.val.2.2 j.val).2 ∈ w.cuts.map Prod.snd
    exact List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
    [DiscreteTopology X] in
omit [DecidableEq X] in
theorem finite_labelKey_retained {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X) {n : ℕ} (hn : 1 ≤ n) :
    (rowLabelKey '' retainedRows o n).Finite := by
  classical
  let S := closedBall o ((n:ℝ)^2)
  have hR : (1:ℝ) ≤ (n:ℝ)^2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  let : Finite S := (hX o ((n:ℝ)^2) hR).1.to_subtype
  refine ((List.finite_length_le S (n^2+1)).image (List.map Subtype.val)).subset ?_
  rintro L ⟨y,hy,rfl⟩
  have hN : rowLength y ≤ n^2 := hy.1
  have hV : coordinateVariation o y.val.1.val ≤ (n:ℝ)^2 := hy.2
  let f : Fin (rowLength y+1) → S := fun i => ⟨rowInitial y i,rowLabel_mem_ball hV i⟩
  refine ⟨List.ofFn f, ?_, ?_⟩
  · simpa using hN
  · simp [List.map_ofFn,f,rowLabelKey, Function.comp_def]

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [BorelSpace X] in
theorem finite_marks_retained (o : X) (n : ℕ) : (rowMarks '' retainedRows o n).Finite := by
  refine (((Finset.Ico (-(n^2:ℤ)) 0).powerset).finite_toSet).subset ?_
  rintro J ⟨y,hy,rfl⟩
  apply Finset.mem_powerset.mpr
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have hj' := Finset.mem_range.mp (y.property hj)
  have hy' : rowLength y ≤ n^2 := hy.1
  have hy'' : (rowLength y:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast hy'
  refine Finset.mem_Ico.mpr ⟨?_,rowMarks_neg y _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)⟩
  change -((n:ℤ)^2) ≤ (j:ℤ)-(rowLength y:ℤ)
  linarith [Int.natCast_nonneg j]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
    [DiscreteTopology X] in
omit [DecidableEq X] in
theorem finite_shapeKey_retained {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X) {n : ℕ} (hn : 1 ≤ n) :
    (shapeKey '' retainedRows o n).Finite :=
  ((finite_labelKey_retained hX o hn).prod (finite_marks_retained o n)).subset (by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,⟨y,hy,rfl⟩⟩)

omit [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem measurable_shapeBlock (o : X) (n : ℕ) (k : List X × Finset ℤ) :
    MeasurableSet {y ∈ retainedRows o n | shapeKey y = k} := by
  let : MeasurableSpace (List X) := ⊤
  exact (measurableSet_retainedRows o n).inter (measurable_shapeKey (measurableSet_singleton k))

end Bost.Index

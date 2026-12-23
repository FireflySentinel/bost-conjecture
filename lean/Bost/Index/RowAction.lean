module

public import Bost.Index.Measure
public import Bost.An.Ops.History

@[expose] public section

noncomputable section
open Set Function

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.Timeline Bost.An Bost.An.Ops

section Action

variable {G X : Type*} [Group G] [MulAction G X]

def windowSmul (o : X) (g : G) (w : WindowCoordinates X) : WindowCoordinates X :=
  (g • w.1, w.2.1, fun i => if i < w.2.1 then ((w.2.2 i).1, g • (w.2.2 i).2) else (0, o))

variable [DecidableEq X]

omit [DecidableEq X] in
theorem windowSmul_mem {o : X} (g : G) {w : WindowCoordinates X} (hw : w ∈ ReducedWindow o) :
    windowSmul o g w ∈ ReducedWindow o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun hn => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i < w.2.1 := hi
    change (if i < w.2.1 then ((w.2.2 i).1, g • (w.2.2 i).2) else (0, o)).1 ∈ Ioo (-1:ℝ) 0
    simp only [hi', ↓reduceIte]
    exact h1 i hi'
  · have hj' : j < w.2.1 := hj
    change (if i < w.2.1 then ((w.2.2 i).1, g • (w.2.2 i).2) else (0, o)).1 <
      (if j < w.2.1 then ((w.2.2 j).1, g • (w.2.2 j).2) else (0, o)).1
    simp only [hij.trans hj', hj', ↓reduceIte]
    exact h2 i j hij hj'
  · have hn' : 0 < w.2.1 := hn
    change g • w.1 ≠ (if 0 < w.2.1 then ((w.2.2 0).1, g • (w.2.2 0).2) else (0, o)).2
    simp only [hn', ↓reduceIte]
    exact fun h => h3 hn' (MulAction.injective g h)
  · have hi' : i + 1 < w.2.1 := hi
    change (if i < w.2.1 then ((w.2.2 i).1, g • (w.2.2 i).2) else (0, o)).2 ≠
      (if i + 1 < w.2.1 then ((w.2.2 (i+1)).1, g • (w.2.2 (i+1)).2) else (0, o)).2
    simp only [show i < w.2.1 by omega, hi', ↓reduceIte]
    exact fun h => h4 i hi' (MulAction.injective g h)
  · have hi' : w.2.1 ≤ i := hi
    change (if i < w.2.1 then ((w.2.2 i).1, g • (w.2.2 i).2) else (0, o)) = (0, o)
    simp only [show ¬ i < w.2.1 by omega, ↓reduceIte]

omit [DecidableEq X] in
theorem windowSmul_one {o : X} {w : WindowCoordinates X} (hw : w ∈ ReducedWindow o) :
    windowSmul o (1 : G) w = w := by
  obtain ⟨-, -, -, -, h5⟩ := hw
  refine Prod.ext (one_smul G w.1) (Prod.ext rfl (funext fun i => ?_))
  change (if i < w.2.1 then ((w.2.2 i).1, (1 : G) • (w.2.2 i).2) else (0, o)) = w.2.2 i
  by_cases hi : i < w.2.1
  · simp only [hi, ↓reduceIte, one_smul]
  · simp only [hi, ↓reduceIte]
    exact (h5 i (not_lt.mp hi)).symm

omit [DecidableEq X] in
theorem windowSmul_mul (o : X) (g h : G) (w : WindowCoordinates X) :
    windowSmul o (g * h) w = windowSmul o g (windowSmul o h w) := by
  refine Prod.ext (mul_smul g h w.1) (Prod.ext rfl (funext fun i => ?_))
  change (if i < w.2.1 then ((w.2.2 i).1, (g * h) • (w.2.2 i).2) else (0, o)) =
    (if i < w.2.1 then ((if i < w.2.1 then ((w.2.2 i).1, h • (w.2.2 i).2) else (0, o)).1,
      g • (if i < w.2.1 then ((w.2.2 i).1, h • (w.2.2 i).2) else (0, o)).2) else (0, o))
  by_cases hi : i < w.2.1
  · simp only [hi, ↓reduceIte, mul_smul]
  · simp only [hi, ↓reduceIte]

variable [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X]

instance (o : X) : MulAction G (RowIndex o) where
  smul g y := ⟨(⟨windowSmul o g y.val.1.val, windowSmul_mem g y.val.1.property⟩, y.val.2), y.property⟩
  one_smul y := Subtype.ext (Prod.ext (Subtype.ext (windowSmul_one y.val.1.property)) rfl)
  mul_smul g h y := Subtype.ext (Prod.ext (Subtype.ext (windowSmul_mul o g h y.val.1.val)) rfl)

end Action

section Coordinates

variable {X : Type*} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X] {o : X}

def rowLength (y : RowIndex o) : ℕ := y.val.1.val.2.1

def rowInitial (y : RowIndex o) : Fin (rowLength y + 1) → X :=
  Fin.cons y.val.1.val.1 fun i => (y.val.1.val.2.2 i).2

def rowOld (y : RowIndex o) : Fin (rowLength y) → ℝ := fun i => (y.val.1.val.2.2 i).1

def rowTimes (y : RowIndex o) (i : ℤ) : ℝ :=
  if 0 ≤ i then 0 else if -(rowLength y : ℤ) ≤ i then (y.val.1.val.2.2 (i + rowLength y).toNat).1
  else i + rowLength y - 1

def rowLabel (y : RowIndex o) (i : ℤ) : X :=
  rowInitial y ⟨min (rowLength y) ((rowLength y : ℤ) + i).toNat, by omega⟩

def rowMarks (y : RowIndex o) : Finset ℤ := y.val.2.image fun j : ℕ => (j : ℤ) - rowLength y

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowOld_mem (y : RowIndex o) (i : Fin (rowLength y)) : rowOld y i ∈ Ioo (-1:ℝ) 0 :=
  y.val.1.property.1 i i.isLt

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
theorem rowOld_nonpos (y : RowIndex o) (i : Fin (rowLength y)) : rowOld y i ≤ 0 :=
  (rowOld_mem y i).2.le

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowMarks_neg (y : RowIndex o) : ∀ i ∈ rowMarks y, i < 0 := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have := Finset.mem_range.mp (y.property hj)
  change j < rowLength y at this
  omega

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowTimes_old (y : RowIndex o) (i : Fin (rowLength y)) :
    rowTimes y ((i : ℤ) - rowLength y) = rowOld y i := by
  have h1 : ¬ (0 ≤ (i : ℤ) - rowLength y) := by have := i.isLt; omega
  have h2 : -(rowLength y : ℤ) ≤ (i : ℤ) - rowLength y := by omega
  rw [rowTimes, ite_eq_right h1, ite_eq_left h2]
  have h3 : ((i : ℤ) - rowLength y + rowLength y).toNat = i := by omega
  rw [h3]
  rfl

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowTimes_monotone (y : RowIndex o) : Monotone (rowTimes y) := by
  have hcut := y.val.1.property.1
  have hinc := y.val.1.property.2.1
  set d := rowLength y with hd
  have hcut' : ∀ k : ℕ, k < d → (y.val.1.val.2.2 k).1 ∈ Ioo (-1:ℝ) 0 := hcut
  have hinc' : ∀ a b : ℕ, a < b → b < d → (y.val.1.val.2.2 a).1 < (y.val.1.val.2.2 b).1 := hinc
  apply monotone_int_of_le_succ
  intro i
  simp only [rowTimes, ← hd]
  by_cases h0 : 0 ≤ i
  · rw [ite_eq_left h0, ite_eq_left (by omega)]
  by_cases h1 : 0 ≤ i + 1
  · rw [ite_eq_right h0, ite_eq_left h1]
    by_cases h2 : -(d : ℤ) ≤ i
    · rw [ite_eq_left h2]
      exact (hcut' _ (by omega)).2.le
    · rw [ite_eq_right h2]
      have : (i : ℝ) + d - 1 ≤ -1 := by
        have : (i : ℝ) + d ≤ 0 := by exact_mod_cast (by omega : i + (d : ℤ) ≤ 0)
        linarith
      linarith
  rw [ite_eq_right h0, ite_eq_right h1]
  by_cases h2 : -(d : ℤ) ≤ i
  · rw [ite_eq_left h2, ite_eq_left (by omega)]
    have h3 : (i + 1 + d).toNat = (i + d).toNat + 1 := by omega
    rw [h3]
    exact (hinc' _ _ (Nat.lt_succ_self _) (by omega)).le
  rw [ite_eq_right h2]
  by_cases h3 : -(d : ℤ) ≤ i + 1
  · rw [ite_eq_left h3]
    have h4 : (i + 1 + d).toNat = 0 := by omega
    rw [h4]
    have h5 : i + 1 + (d : ℤ) = 0 := by omega
    have h6 : (i : ℝ) + d - 1 = -2 := by
      have : (i : ℝ) + d = -1 := by exact_mod_cast (by omega : i + (d : ℤ) = -1)
      linarith
    rw [h6]
    have := (hcut' 0 (by omega)).1
    linarith
  rw [ite_eq_right h3]
  push_cast
  linarith

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X] [Countable X] in
theorem measurable_rowLength : Measurable (rowLength (o := o)) :=
  (measurable_length o).comp (measurable_fst.comp measurable_subtype_coe)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X]
    [Countable X] in
theorem measurable_rowMarks : Measurable (rowMarks (o := o)) := by
  have h : Measurable fun p : Finset ℕ × ℕ => p.1.image (fun j : ℕ => (j:ℤ)-p.2) :=
    measurable_of_countable _
  exact h.comp ((measurable_snd.comp measurable_subtype_coe).prodMk measurable_rowLength)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X]
    [Countable X] in
theorem measurable_rowTimes (i : ℤ) : Measurable (fun y : RowIndex o => rowTimes y i) := by
  let F (k : ℕ) (y : RowIndex o) := if 0 ≤ i then 0 else
    if -(k:ℤ) ≤ i then (y.val.1.val.2.2 (i+k).toNat).1 else i+k-1
  have h (k : ℕ) : Measurable (F k) := by
    unfold F
    split_ifs
    · exact measurable_const
    · exact measurable_fst.comp ((measurable_pi_apply (i+k).toNat).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp
          (measurable_fst.comp measurable_subtype_coe)))))
    · exact measurable_const
  exact (measurable_from_prod_countable_left (f := fun p : RowIndex o × ℕ => F p.2 p.1) h).comp
    (measurable_id.prodMk measurable_rowLength)

def rowLabelKey (y : RowIndex o) : List X := List.ofFn (rowInitial y)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem measurable_rowLabelKey :
    letI : MeasurableSpace (List X) := ⊤
    Measurable (rowLabelKey (o := o)) := by
  let : MeasurableSpace (List X) := ⊤
  let f (n : ℕ) (y : RowIndex o) := y.val.1.val.1 ::
     List.ofFn (fun i : Fin n => (y.val.1.val.2.2 i).2)
  have hf (n : ℕ) : Measurable (f n) := by
    change Measurable ((fun p : X × (Fin n → X) => p.1 :: List.ofFn p.2) ∘
      (fun y : RowIndex o => (y.val.1.val.1, fun i : Fin n => (y.val.1.val.2.2 i).2)))
    refine (measurable_of_countable (fun p : X × (Fin n → X) => p.1 :: List.ofFn p.2)).comp ?_
    refine (measurable_fst.comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_subtype_coe))).prodMk ?_
    exact Measurable.of_eval fun i => measurable_snd.comp ((measurable_pi_apply i.val).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_subtype_coe)))))
  have h := (measurable_from_prod_countable_left (f := fun p : RowIndex o × ℕ => f p.2 p.1) hf).comp
    (measurable_id.prodMk measurable_rowLength)
  convert h using 1
  funext y
  simp only [rowLabelKey, rowInitial, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowLabel_eq_of_key {y y' : RowIndex o} (h : rowLabelKey y = rowLabelKey y') (i : ℤ) :
    rowLabel y i = rowLabel y' i := by
  have hlen : rowLength y = rowLength y' := by
    have hh := congrArg List.length h
    simp only [rowLabelKey, List.length_ofFn, Nat.add_right_cancel_iff] at hh
    exact hh
  let j := min (rowLength y) ((rowLength y : ℤ)+i).toNat
  have hj : j < (rowLabelKey y).length := by
    simp only [rowLabelKey, List.length_ofFn]
    exact Nat.lt_succ_of_le (min_le_left _ _)
  have hj' : j < (rowLabelKey y').length := h ▸ hj
  have h₁ : (rowLabelKey y)[j] = rowLabel y i := by
    simp only [rowLabelKey, List.getElem_ofFn, rowLabel, j]
  have h₂ : (rowLabelKey y')[j] = rowLabel y' i := by
    simp only [rowLabelKey, List.getElem_ofFn, rowLabel, j, hlen]
  have hh := congrArg (fun L : List X => L[j]?) h
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', h₁, h₂] at hh
  exact Option.some.inj hh

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowTimes_eq_update {y y' : RowIndex o} (h : rowLength y = rowLength y') :
    rowTimes y = Function.updateFinset (rowTimes y') ((Finset.Ico (-(rowLength y:ℤ)) 0).erase 0)
      (fun i => rowTimes y i) := by
  funext i
  rw [Function.updateFinset]
  split_ifs with hi
  · rfl
  have hnot : ¬ (-(rowLength y:ℤ) ≤ i ∧ i < 0) := by
    intro hmem
    exact hi (Finset.mem_erase.mpr ⟨ne_of_lt hmem.2, Finset.mem_Ico.mpr hmem⟩)
  unfold rowTimes
  rw [h]
  by_cases hzero : 0 ≤ i
  · simp [hzero]
  · have hless : ¬ (-(rowLength y':ℤ) ≤ i) := fun hle => hnot ⟨by simpa [h] using hle, lt_of_not_ge hzero⟩
    simp [hzero, hless]

variable {G : Type*} [Group G] [MulAction G X]

def rowHistory (σ : X → G) (y : RowIndex o) : History G where
  b i := σ (rowLabel y i)
  tame := by
    apply (Set.finite_Ico (-(rowLength y : ℤ) - 1) 0).subset
    intro i hi
    simp only [Set.mem_Ico]
    by_contra h
    exact hi (congrArg σ (congrArg (rowInitial y) (Fin.ext (show min _ _ = min _ _ by omega))))
  tail i hi :=
    congrArg σ (congrArg (rowInitial y) (Fin.ext (show min _ _ = min _ _ by omega)))

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowHistory_label (σ : X → G) (hσ : ∀ x, σ x • o = x) (y : RowIndex o) (i : ℤ) :
    (rowHistory σ y).b i • o = rowLabel y i := hσ _

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowLabel_initial (y : RowIndex o) (k : Fin (rowLength y + 1)) :
    rowLabel y ((k : ℤ) - rowLength y) = rowInitial y k := by
  exact congrArg (rowInitial y) (Fin.ext (show min _ _ = _ by omega))

omit [DecidableEq X] in
omit [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowLength_smul (g : G) (y : RowIndex o) : rowLength (g • y) = rowLength y := rfl

omit [DecidableEq X] in
omit [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowInitial_smul (g : G) (y : RowIndex o) (k : Fin (rowLength y + 1)) :
    rowInitial (g • y) k = g • rowInitial y k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · rfl
  · change (if (i : ℕ) < y.val.1.val.2.1 then ((y.val.1.val.2.2 i).1, g • (y.val.1.val.2.2 i).2)
      else (0, o)).2 = _
    simp only [show (i : ℕ) < y.val.1.val.2.1 from i.isLt, ↓reduceIte]
    rfl

omit [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] in
omit [DecidableEq X] in
theorem rowLabel_smul (g : G) (y : RowIndex o) (i : ℤ) :
    rowLabel (g • y) i = g • rowLabel y i :=
  rowInitial_smul g y _

omit [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] in
omit [DecidableEq X] in
theorem rowTimes_smul (g : G) (y : RowIndex o) : rowTimes (g • y) = rowTimes y := by
  funext i
  unfold rowTimes
  rw [rowLength_smul]
  by_cases h0 : 0 ≤ i
  · simp only [h0, ↓reduceIte]
  by_cases h1 : -(rowLength y : ℤ) ≤ i
  · simp only [h0, h1, ↓reduceIte]
    change (if (i + rowLength y).toNat < y.val.1.val.2.1 then
      ((y.val.1.val.2.2 (i + rowLength y).toNat).1, g • (y.val.1.val.2.2 (i + rowLength y).toNat).2)
      else (0, o)).1 = _
    have h2 : (i + rowLength y).toNat < y.val.1.val.2.1 := by
      change (i + rowLength y).toNat < rowLength y
      omega
    simp only [h2, ↓reduceIte]
  · simp only [h0, h1, ↓reduceIte]

end Coordinates

end Bost.Index

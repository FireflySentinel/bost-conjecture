module

public import Bost.LocallyCompact.CosetCylinderCoordinates

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped VectorMeasure

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def ReducedWindow (o : X) : Set (WindowCoordinates X) := {w |
  (∀ i : ℕ, i < w.2.1 → (w.2.2 i).1 ∈ Ioo (-1:ℝ) 0) ∧
  (∀ i j : ℕ, i < j → j < w.2.1 → (w.2.2 i).1 < (w.2.2 j).1) ∧
  (0 < w.2.1 → w.1 ≠ (w.2.2 0).2) ∧
  (∀ i : ℕ, i+1 < w.2.1 → (w.2.2 i).2 ≠ (w.2.2 (i+1)).2) ∧
  (∀ i : ℕ, w.2.1 ≤ i → w.2.2 i = (0,o))}

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [DecidableEq X] in
theorem measurableSet_reducedWindow (o : X) : MeasurableSet (ReducedWindow o) := by
  let W := WindowCoordinates X
  let length : W → ℕ := fun w => w.2.1
  let cut (i : ℕ) : W → ℝ × X := fun w => w.2.2 i
  have hlen : Measurable length := measurable_snd.fst
  have hcut (i : ℕ) : Measurable (cut i) := (measurable_pi_apply i).comp measurable_snd.snd
  have himp {s t : Set W} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      MeasurableSet {x | x ∈ s → x ∈ t} := by
    convert hs.compl.union ht using 1
    ext x
    exact imp_iff_not_or
  have h₁ : MeasurableSet {w : W | ∀ i : ℕ, i < length w → (cut i w).1 ∈ Ioo (-1:ℝ) 0} := by
    rw [Set.ofPred_forall (fun i : ℕ => fun w : W => i < length w → (cut i w).1 ∈ Ioo (-1:ℝ) 0)]
    exact MeasurableSet.iInter fun i => himp (measurableSet_lt (measurable_const (a := i)) hlen)
      ((hcut i).fst measurableSet_Ioo)
  have h₂ : MeasurableSet {w : W | ∀ i j : ℕ, i < j → j < length w → (cut i w).1 < (cut j w).1} := by
    rw [Set.ofPred_forall (fun i : ℕ => fun w : W => ∀ j : ℕ,
      i < j → j < length w → (cut i w).1 < (cut j w).1)]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.ofPred_forall (fun j : ℕ => fun w : W => i < j → j < length w → (cut i w).1 < (cut j w).1)]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hij : i < j
    · simpa only [hij,true_implies,Set.mem_ofPred_eq] using himp (measurableSet_lt (measurable_const (a := j)) hlen)
        (measurableSet_lt (hcut i).fst (hcut j).fst)
    · simp [hij]
  have h₃ : MeasurableSet {w : W | 0 < length w → w.1 ≠ (cut 0 w).2} :=
    himp (measurableSet_lt (measurable_const (a := 0)) hlen)
      (measurableSet_eq_fun measurable_fst (hcut 0).snd).compl
  have h₄ : MeasurableSet {w : W | ∀ i : ℕ, i+1 < length w → (cut i w).2 ≠ (cut (i+1) w).2} := by
    rw [Set.ofPred_forall (fun i : ℕ => fun w : W => i+1 < length w → (cut i w).2 ≠ (cut (i+1) w).2)]
    exact MeasurableSet.iInter fun i => himp (measurableSet_lt (measurable_const (a := i+1)) hlen)
      (measurableSet_eq_fun (hcut i).snd (hcut (i+1)).snd).compl
  have h₅ : MeasurableSet {w : W | ∀ i : ℕ, length w ≤ i → cut i w = (0,o)} := by
    rw [Set.ofPred_forall (fun i : ℕ => fun w : W => length w ≤ i → cut i w = (0,o))]
    exact MeasurableSet.iInter fun i => himp (measurableSet_le hlen (measurable_const (a := i)))
      (measurableSet_eq_fun (hcut i) (measurable_const (a := (0,o))))
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
private theorem changesLabel_ofFn {n : ℕ} (x : X) (f : Fin n → ℝ × X)
    (h₀ : ∀ i : Fin n, i.val = 0 → x ≠ (f i).2)
    (h₁ : ∀ i j : Fin n, i.val+1=j.val → (f i).2 ≠ (f j).2) :
    ChangesLabel x (List.ofFn f) := by
  induction n generalizing x with
  | zero => simp [ChangesLabel]
  | succ n ih =>
    rw [List.ofFn_succ,ChangesLabel]
    exact ⟨h₀ 0 rfl,ih (f 0).2 (fun i => f i.succ)
      (fun i hi => h₁ 0 i.succ (by simp [hi]))
      (fun i j hij => h₁ i.succ j.succ (by simp only [Fin.val_succ]; omega))⟩

omit [DecidableEq X] in
omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem decodeWindow_reduced (o : X) {w : WindowCoordinates X} (hw : w ∈ ReducedWindow o) :
    ((decodeWindow w).cuts.Pairwise fun c d => c.1 < d.1) ∧
    (∀ c ∈ (decodeWindow w).cuts, c.1 ∈ Ioo (-1:ℝ) 0) ∧
    ChangesLabel (decodeWindow w).initial (decodeWindow w).cuts := by
  obtain ⟨hi,hs,hfirst,hchange,_⟩ := hw
  refine ⟨?_,?_,?_⟩
  · rw [decodeWindow,List.pairwise_iff_getElem]
    intro i j hI hJ hij
    simp only [List.getElem_ofFn]
    exact hs i j hij (by simpa using hJ)
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact hi i.val i.isLt
  · apply changesLabel_ofFn
    · intro i hi
      change w.1 ≠ (w.2.2 i.val).2
      simpa only [hi] using hfirst (hi ▸ i.isLt)
    · intro i j hij
      rw [← hij]
      exact hchange i.val (hij.symm ▸ j.isLt)

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem windowCoordinates_decodeWindow (o : X) {w : WindowCoordinates X} (hw : w ∈ ReducedWindow o) :
    windowCoordinates o (decodeWindow w) = w := by
  obtain ⟨_,_,_,_,hpad⟩ := hw
  refine Prod.ext rfl (Prod.ext (by simp [decodeWindow,windowCoordinates]) ?_)
  funext i
  by_cases hi : i < w.2.1
  · simp [decodeWindow,windowCoordinates,hi]
  · simp [decodeWindow,windowCoordinates,hi,hpad i (le_of_not_gt hi)]

theorem vectorMeasure_ext_of_reducedWindow_cylinders
    [StandardBorelSpace (WindowCoordinates X)] (o : X) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] (μ ν : VectorMeasure (ReducedWindow o) D)
    (h :
      let coord := fun w : ReducedWindow o => normalizedCylinderCoordinates w.val
      ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials (WindowCylinderIndex X),
        ∫ᵛ x, f x ∂<•(((μ.map coord)-(ν.map coord)).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  let : StandardBorelSpace (ReducedWindow o) := (measurableSet_reducedWindow o).standardBorel
  let coord := fun w : ReducedWindow o => normalizedCylinderCoordinates w.val
  refine vectorMeasure_ext_of_cylinder_polynomials coord
    (measurable_normalizedCylinderCoordinates.comp measurable_subtype_coe) ?_ μ ν ?_
  · intro x y hxy
    obtain ⟨hp,hpi,hpc⟩ := decodeWindow_reduced o x.property
    obtain ⟨hq,hqi,hqc⟩ := decodeWindow_reduced o y.property
    have he := eq_of_normalizedCylinderCoordinates_eq o _ _ hp hq hpi hqi hpc hqc
      (by simpa only [windowCoordinates_decodeWindow o x.property,windowCoordinates_decodeWindow o y.property] using hxy)
    apply Subtype.ext
    simpa only [windowCoordinates_decodeWindow o x.property,windowCoordinates_decodeWindow o y.property]
      using congrArg (windowCoordinates o) he
  · exact h

end Bost.LocallyCompact.Timeline

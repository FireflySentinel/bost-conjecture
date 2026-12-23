module

public import Bost.LocallyCompact.CosetReducedWindowBorel
public import Bost.LocallyCompact.HaarWindowVariation
public import Bost.LocallyCompact.HaarResidualLocality

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private theorem changesLabel_getElem {l : List (ℝ × X)} {x : X} (h : ChangesLabel x l)
    (i : ℕ) (hi : i+1 < l.length) : l[i].2 ≠ l[i+1].2 := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l => exact h.2.1
    | succ i =>
      exact ih h.2 i (by simpa using Nat.lt_of_succ_lt_succ hi)

omit [DecidableEq X] in
theorem windowCoordinates_mem_reducedWindow (o : X) {p : Timeline X}
    (hs : p.cuts.Pairwise fun c d => c.1 < d.1) (hi : ∀ c ∈ p.cuts, c.1 ∈ Ioo (-1:ℝ) 0)
    (hc : ChangesLabel p.initial p.cuts) : windowCoordinates o p ∈ ReducedWindow o := by
  have hr (i : ℕ) (h : i < p.cuts.length) :
      ((windowCoordinates o p).2.2 i) = p.cuts[i] := by
    simp only [windowCoordinates,List.getElem?_eq_getElem h,Option.getD_some]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i h
    rw [hr i h]
    exact hi _ (List.getElem_mem h)
  · intro i j hij h
    rw [hr i (hij.trans h),hr j h]
    exact List.pairwise_iff_getElem.mp hs i j _ h hij
  · intro h
    have h' : 0 < p.cuts.length := h
    rw [hr 0 h']
    have key : ∀ (l : List (ℝ × X)) (hl : 0 < l.length), ChangesLabel p.initial l →
        p.initial ≠ l[0].2 := by
      intro l hl hcl
      cases l with
      | nil => simp at hl
      | cons c l => exact hcl.1
    exact key p.cuts h' hc
  · intro i h
    have h' : i + 1 < p.cuts.length := h
    rw [hr i (by omega),hr (i+1) h']
    exact changesLabel_getElem hc i h'
  · intro i h
    simp only [windowCoordinates,List.getElem?_eq_none (show p.cuts.length ≤ i from h),Option.getD_none]

omit [DecidableEq X] in
theorem start_le_of_mem {s : ℝ} {d : Segments X} {c : ℝ × X} (hc : c ∈ starts s d) : s ≤ c.1 := by
  induction d generalizing s with
  | nil => simp [starts] at hc
  | cons z d ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact le_rfl
    · exact (le_add_of_nonneg_right z.1.coe_nonneg).trans (ih hc)

omit [DecidableEq X] in
theorem pairwise_starts_strict (s : ℝ) (d : Segments X) (hd : ∀ c ∈ d, (0:ℝ) < c.1) :
    (starts s d).Pairwise fun c e => c.1 < e.1 := by
  induction d generalizing s with
  | nil => exact List.Pairwise.nil
  | cons c d ih =>
    rw [starts,List.pairwise_cons]
    exact ⟨fun e he => (lt_add_of_pos_right s (hd c List.mem_cons_self)).trans_le (start_le_of_mem he),
      ih (s+c.1) (fun a ha => hd a (List.mem_cons_of_mem _ ha))⟩

end Bost.LocallyCompact.Timeline

namespace Bost.LocallyCompact.HaarWords

open Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
theorem markedNormalizedWindow_reduced_of_long {m l : ℕ} (o : X) (initial : Fin (l+1) → X)
    (old : Fin l → ℝ) (v : ℤ → ℝ) (J : Finset ℤ) (hJ : ∀ i ∈ J, 0 < i)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (hOld : ∀ i, old i ≤ 0)
    (hT : 1 ≤ ∑ j, (t j:ℝ)) (ht : ∀ j, (0:ℝ) < t j) :
    let z := markedNormalizedWindow o initial old v J u t
    z.1 ∈ ReducedWindow o ∧ z.2 ⊆ Finset.range z.1.2.1 := by
  dsimp only
  rw [markedNormalizedWindow_eq_of_long o initial (l' := 0) (fun _ => o) old (fun _ => 0) v
    (fun _ => 0) J hJ u t hOld (fun i => Fin.elim0 i) hT]
  dsimp only [markedNormalizedWindow]
  refine ⟨?_,fun i hi => Finset.mem_range.mpr ((mem_windowMarks ..).mp hi).1⟩
  let w := normalizedWindow (labelKey o (fun _ : Fin (0+1) => o) u) (fun _ => 0) t
  have hw : w.cuts.Pairwise fun c d => c.1 < d.1 := by
    simp only [w,normalizedWindow,List.ofFn_zero,List.nil_append]
    refine pairwise_starts_strict _ _ fun c hc => ?_
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ht i
  refine windowCoordinates_mem_reducedWindow o (pairwise_reduceWindowCuts _ _ _ _ hw)
    (fun _ hc => cut_mem_Ioo_of_reduceWindowCuts _ _ _ _ hc) ?_
  exact changesLabel_reduceWindowCuts _ _ _ _ (hw.imp fun h => h.le)

omit [IsIsometricSMul G X] in
theorem ae_markedNormalizedWindow_reduced {m l : ℕ} (o : X) (initial : Fin (l+1) → X)
    (old : Fin l → ℝ) (v : ℤ → ℝ) (J : Finset ℤ) (hJ : ∀ i ∈ J, 0 < i) (hOld : ∀ i, old i ≤ 0)
    (ν : Measure (Fin (m+1) → HaarLabel G)) [SFinite ν] (T : ℝ) :
    ∀ᵐ z ∂ν.prod (durationMeasure m T), (1 ≤ ∑ j, (z.2 j:ℝ)) →
      let y := markedNormalizedWindow o initial old v J z.1 z.2
      y.1 ∈ ReducedWindow o ∧ y.2 ⊆ Finset.range y.1.2.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_positive m T)] with z hz hT
  exact markedNormalizedWindow_reduced_of_long o initial old v J hJ z.1 z.2 hOld hT hz

end Bost.LocallyCompact.HaarWords

module

public import Bost.LocallyCompact.CosetWindowExterior

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def cutLabels (x : X) : List (ℝ × X) → List (ℝ × X × X)
  | [] => []
  | (t,y)::ts => (t,x,y)::cutLabels y ts

omit [DecidableEq X] in
@[simp] theorem length_cutLabels (x : X) (cs : List (ℝ × X)) : (cutLabels x cs).length = cs.length := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    simp only [cutLabels,List.length_cons,ih]

omit [DecidableEq X] in
theorem cutLabels_forgetBefore (x : X) (cs : List (ℝ × X)) :
    (cutLabels x cs).map (fun q => (q.1,q.2.2)) = cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    simp only [cutLabels,List.map_cons,ih]

omit [DecidableEq X] in
theorem cutLabels_times (x : X) (cs : List (ℝ × X)) :
    (cutLabels x cs).map Prod.fst = cs.map Prod.fst := by
  calc
    _ = ((cutLabels x cs).map (fun q => (q.1,q.2.2))).map Prod.fst := by
      simp only [List.map_map,Function.comp_def]
    _ = _ := by rw [cutLabels_forgetBefore]

def visibleCut (a b : ℝ) (c : ℝ × X × X) : Bool :=
  decide (a < c.1 ∧ c.1 < b ∧ c.2.1 ≠ c.2.2)

theorem cutLabels_reduceWindowCuts (a b : ℝ) (x : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) :
    cutLabels (reduceWindowCuts a b x cs).initial (reduceWindowCuts a b x cs).cuts =
      (cutLabels x cs).filter (visibleCut a b) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hcs
    by_cases ha : t ≤ a
    · simpa only [reduceWindowCuts,ite_eq_left ha,cutLabels,visibleCut,List.filter_cons,
        not_lt_of_ge ha,false_and,decide_false,Bool.false_eq_true,ite_false] using ih y hs
    · by_cases hb : b ≤ t
      · have hf : (cutLabels y cs).filter (visibleCut a b) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c hc
          have hc' : (c.1,c.2.2) ∈ cs := by
            rw [← cutLabels_forgetBefore y cs]
            exact List.mem_map.mpr ⟨c,hc,rfl⟩
          have hnb : ¬ c.1 < b := not_lt_of_ge (hb.trans (ht _ hc'))
          simp [visibleCut,hnb]
        simp only [reduceWindowCuts,ite_eq_right ha,ite_eq_left hb,cutLabels,visibleCut,List.filter_cons,
          not_lt_of_ge hb,false_and,and_false,decide_false,Bool.false_eq_true,ite_false]
        exact hf.symm
      · by_cases he : x = y
        · subst y
          simpa only [reduceWindowCuts,ite_eq_right ha,ite_eq_right hb,ite_eq_left rfl,cutLabels,visibleCut,List.filter_cons,
            ne_self_iff_false,and_false,decide_false,Bool.false_eq_true,ite_false,ite_true] using ih x hs
        · have hi := initial_reduceWindowCuts_eq a b y cs (fun d hd => (lt_of_not_ge ha).trans_le (ht d hd))
          have hvis : visibleCut a b (t,x,y) = true := decide_eq_true ⟨lt_of_not_ge ha,lt_of_not_ge hb,he⟩
          simp only [reduceWindowCuts,ite_eq_right ha,ite_eq_right hb,ite_eq_right he,cutLabels,List.filter_cons,hvis,ite_true]
          exact congrArg (List.cons (t,x,y)) (by simpa only [hi] using ih y hs)

theorem mem_cutLabels_reduceWindow (a b : ℝ) (p : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 ≤ d.1) (c : ℝ × X × X) :
    c ∈ cutLabels (reduceWindow a b p).initial (reduceWindow a b p).cuts ↔
      c ∈ cutLabels p.initial p.cuts ∧ a < c.1 ∧ c.1 < b ∧ c.2.1 ≠ c.2.2 := by
  rw [reduceWindow,cutLabels_reduceWindowCuts a b p.initial p.cuts hp]
  simp [visibleCut]

omit [DecidableEq X] in
theorem cutLabels_pairwise (x : X) (cs : List (ℝ × X))
    (h : cs.Pairwise fun c d => c.1 < d.1) : (cutLabels x cs).Pairwise fun c d => c.1 < d.1 := by
  have hs : (cs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr h
  rw [← cutLabels_times x cs] at hs
  exact List.pairwise_map.mp hs

omit [DecidableEq X] in
theorem cutLabels_uniqueAtTime (x : X) (cs : List (ℝ × X))
    (hp : cs.Pairwise fun c d => c.1 < d.1) {c d : ℝ × X × X}
    (hc : c ∈ cutLabels x cs) (hd : d ∈ cutLabels x cs) (ht : c.1 = d.1) : c = d := by
  have h := (List.pairwise_iff_getElem.mp (cutLabels_pairwise x cs hp))
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact False.elim ((ne_of_lt (h i j hi hj hij)) ht)
  · rfl
  · exact False.elim ((ne_of_gt (h j i hj hi hji)) ht)

omit [DecidableEq X] in
theorem cutLabels_getElem (o x : X) (cs : List (ℝ × X)) (i : ℕ) (hi : i < cs.length) :
    let w := windowCoordinates o (⟨x,cs⟩ : Timeline X)
    (cutLabels x cs)[i]'(by simpa only [length_cutLabels] using hi) =
      ((w.2.2 i).1,beforeWindowCut w i,afterWindowCut w i) := by
  induction cs generalizing x i with
  | nil => simp at hi
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < cs.length := Nat.lt_of_succ_lt_succ hi
      cases i with
      | zero =>
        cases cs with
        | nil => simp at h
        | cons c cs => cases c; rfl
      | succ i =>
        simpa only [cutLabels,List.getElem_cons_succ,windowCoordinates,beforeWindowCut,afterWindowCut,
          Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.getElem?_cons_succ] using ih y (i+1) h

theorem reducedWindow_labels_at_time (o : X) (a b : ℝ) (p : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 < d.1) {c : ℝ × X × X}
    (hc : c ∈ cutLabels p.initial p.cuts) (j : ℕ) :
    let w := windowCoordinates o (reduceWindow a b p)
    j < w.2.1 → (w.2.2 j).1 = c.1 →
      beforeWindowCut w j = c.2.1 ∧ afterWindowCut w j = c.2.2 := by
  intro w hj ht
  let q := reduceWindow a b p
  have he := cutLabels_getElem o q.initial q.cuts j hj
  have hm : ((w.2.2 j).1,beforeWindowCut w j,afterWindowCut w j) ∈ cutLabels q.initial q.cuts := by
    rw [← he]
    exact List.getElem_mem _
  have h' := ((mem_cutLabels_reduceWindow a b p (hp.imp fun h => h.le) _).mp hm).1
  have hLabel := cutLabels_uniqueAtTime p.initial p.cuts hp h' hc ht
  exact ⟨congrArg (fun z : ℝ × X × X => z.2.1) hLabel,congrArg (fun z : ℝ × X × X => z.2.2) hLabel⟩

end Bost.LocallyCompact.Timeline

module

public import Bost.LocallyCompact.HaarMarkedWindowSupport
public import Bost.LocallyCompact.CosetCylinderPrimitive
public import Bost.LocallyCompact.CosetHistoryAverage
public import Bost.LocallyCompact.HaarTimeSimplex
public import Bost.An.Conn.Step

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact.Timeline

variable {X : Type*}

@[simp] theorem length_starts (s : ℝ) (u : Segments X) : (starts s u).length = List.length u := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => simp only [starts,List.length_cons,ih]

theorem getElem_starts (s : ℝ) (u : Segments X) (i : ℕ) (hi : i < List.length u) :
    (starts s u)[i]'(by simpa only [length_starts] using hi) = (s+Segments.length (u.take i),u[i].2) := by
  induction u generalizing s i with
  | nil => simp at hi
  | cons c u ih =>
    cases i with
    | zero => simp [starts,Segments.length]
    | succ i =>
      have hi' : i < List.length u := Nat.lt_of_succ_lt_succ hi
      simp only [starts,List.getElem_cons_succ,List.take_succ_cons]
      rw [ih (s+c.1) i hi']
      simp [Segments.length,add_assoc]

end Bost.LocallyCompact.Timeline

namespace Bost.LocallyCompact

open Timeline

variable {X : Type*}

private theorem sum_take_durations {m : ℕ} (t : Fin m → NNReal) (a : Fin m → X) :
    ∀ n (_ : n ≤ m), Segments.length ((List.ofFn fun j => (t j,a j)).take n) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < n), (t j:ℝ) := by
  classical
  intro n
  induction n with
  | zero => simp [Segments.length]
  | succ n ih =>
    intro hn
    let j : Fin m := ⟨n,by omega⟩
    have hlist : n < (List.ofFn fun i => (t i,a i)).length := by rw [List.length_ofFn]; exact j.isLt
    have he : Finset.univ.filter (fun j : Fin m => j.val < n+1) =
        insert j (Finset.univ.filter (fun j : Fin m => j.val < n)) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff,j]
      omega
    rw [List.take_succ_eq_append_getElem hlist,Segments.length_append,ih (Nat.le_of_succ_le hn),
      List.getElem_ofFn,he,Finset.sum_insert]
    · simp [Segments.length,j,add_comm]
    · simp [j]

theorem normalizedWindow_pairwise [DecidableEq X] {m l : ℕ} (k : LabelKey X m l) (old : Fin l → ℝ)
    (t : Fin m → NNReal) (ho : StrictMono old) (ho₀ : ∀ i, old i < 0) (ht : ∀ i, (0:ℝ) < t i) :
    (normalizedWindow k old t).cuts.Pairwise fun c d => c.1 < d.1 := by
  let T := Segments.length (List.ofFn fun j => (t j,k.1 j))
  change ((List.ofFn fun i => (old i-T,k.2.1 i.succ)) ++
    starts (-T) (List.ofFn fun j => (t j,k.2.2 j))).Pairwise _
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [List.getElem_ofFn] using sub_lt_sub_right
      (ho (show (⟨i,by simpa using hi⟩ : Fin l) < ⟨j,by simpa using hj⟩ from hij)) T
  · apply pairwise_starts_strict
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact ht j
  · intro c hc d hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (show old j-T < -T by linarith [ho₀ j]).trans_le (start_le_of_mem hd)

variable [DecidableEq X]

omit [DecidableEq X] in
theorem normalizedWindow_cutLabels {m l : ℕ} (k : LabelKey X m l) (old : Fin l → ℝ)
    (t : Fin m → NNReal) (i : Fin m) (hi : 0 < i.val) :
    let p := normalizedWindow k old t
    let j : Fin m := ⟨i.val-1,by omega⟩
    (durationCumulative t j-(∑ u, (t u:ℝ)),k.2.2 j,k.2.2 i) ∈ cutLabels p.initial p.cuts := by
  intro p j
  let T := Segments.length (List.ofFn fun j => (t j,k.1 j))
  let cs : List (ℝ × X) := List.ofFn fun i => (old i-T,k.2.1 i.succ)
  let us : Segments X := List.ofFn fun j => (t j,k.2.2 j)
  let w := windowCoordinates (k.2.1 0) p
  let n := i.val+l
  have hlen : cs.length = l := List.length_ofFn
  have hn : n < p.cuts.length := by
    change i.val+l < (cs ++ starts (-T) us).length
    rw [List.length_append,hlen,length_starts]
    simpa [us,add_comm] using Nat.add_lt_add_right i.isLt l
  have hCut := cutLabels_getElem (k.2.1 0) p.initial p.cuts n hn
  have hcur : (w.2.2 n) = (durationCumulative t j-(∑ u, (t u:ℝ)),k.2.2 i) := by
    change (p.cuts[n]?).getD _ = _
    rw [List.getElem?_eq_getElem hn,Option.getD_some]
    have h := List.getElem_append_right' cs (l₂ := starts (-T) us)
      (i := i.val) (by simpa only [length_starts,us,List.length_ofFn] using i.isLt)
    simp only [hlen] at h
    change (cs ++ starts (-T) us)[i.val+l]'(by rw [List.length_append,hlen,length_starts]; simpa [us,add_comm] using Nat.add_lt_add_right i.isLt l) = _
    rw [← h,getElem_starts (-T) us i.val (by simpa only [us,List.length_ofFn] using i.isLt)]
    have he : Finset.univ.filter (fun r : Fin m => r.val < i.val) = Finset.Iic j := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic,Fin.le_def,j]
      omega
    simp only [us,sum_take_durations t (fun j => k.2.2 j) i.val i.isLt.le,he,
      List.getElem_ofFn]
    have hT : T = ∑ u, (t u:ℝ) := by simp [T,Segments.length,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [hT,durationCumulative]
    congr 1
    ring
  have hprev : beforeWindowCut w n = k.2.2 j := by
    have hn₀ : n ≠ 0 := by dsimp [n]; omega
    have hn' : n-1 < p.cuts.length := (Nat.sub_le _ _).trans_lt hn
    rw [beforeWindowCut,ite_eq_right hn₀]
    change ((p.cuts[n-1]?).getD _).2 = _
    rw [List.getElem?_eq_getElem hn',Option.getD_some]
    have h := List.getElem_append_right' cs (l₂ := starts (-T) us)
      (i := j.val) (by simpa only [length_starts,us,List.length_ofFn] using j.isLt)
    simp only [hlen,show (j.val+l) = n-1 by dsimp [j,n]; omega] at h
    have hn'' : n-1 < (cs ++ starts (-T) us).length := hn'
    change ((cs ++ starts (-T) us)[n-1]'hn'').2 = _
    rw [← h,getElem_starts (-T) us j.val (by simpa only [us,List.length_ofFn] using j.isLt)]
    change ((List.ofFn (fun j : Fin m => (t j,k.2.2 j)))[j.val]'(by rw [List.length_ofFn]; exact j.isLt)).2 = _
    rw [List.getElem_ofFn]
  have ha : afterWindowCut w n = k.2.2 i := congrArg Prod.snd hcur
  have ht : (w.2.2 n).1 = durationCumulative t j-(∑ u, (t u:ℝ)) := congrArg Prod.fst hcur
  have hmem := List.getElem_mem (show n < (cutLabels p.initial p.cuts).length by
    simpa only [length_cutLabels] using hn)
  rwa [hCut,ht,hprev,ha] at hmem

end Bost.LocallyCompact

namespace Bost.LocallyCompact.HaarWords

open Bost.An.Ops Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [DecidableEq X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem groupValue_endpoint_prod (u : List (HaarLabel G)) :
    HaarLabel.groupValue (endpoint u) = (u.map HaarLabel.groupValue).prod := by
  induction u with
  | nil => rfl
  | cons u us ih => simp only [endpoint,HaarLabel.groupValue_mul,List.map_cons,List.prod_cons,ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
private theorem wordPrefix_eq_walk {m : ℕ} (u : Fin (m+1) → HaarLabel G) (i : Fin (m+2)) :
    wordPrefix u i = Bost.An.Rows.walk (fun k => HaarLabel.groupValue (u k)) i.val := by
  have he : (List.ofFn fun j : Fin i.val => u ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩) =
      (List.ofFn u).take i.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,min_eq_left (Nat.le_of_lt_succ i.isLt)]
    · intro j hj hj'
      simp only [List.getElem_ofFn,List.getElem_take]
  rw [wordPrefix,groupEndpoint,he,groupValue_endpoint_prod,Bost.An.Rows.walk,List.map_take,List.map_ofFn]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
omit [DecidableEq X] in
theorem kernelLabels_eq_added {m : ℕ} (o : X) (x : History G)
    (u : Fin (m+1) → HaarLabel G) (i : Fin m) :
    kernelLabels x u ((i.val:ℤ)+1) • o = addedLabels o u i := by
  have hu : Fin.cons (HaarLabel.groupValue (u 0)) (fun j : Fin m => HaarLabel.groupValue (u j.succ)) =
      fun j => HaarLabel.groupValue (u j) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [kernelLabels,Bost.An.Rows.extendB,ite_eq_right (by omega),hu,addedLabels,wordPrefix_eq_walk]
  congr 2

private theorem kernelTimes_eq_cumulative {m : ℕ} (v : ℤ → ℝ) (t : Fin m → NNReal) (i : Fin m) :
    kernelTimes v t ((i.val:ℤ)+1) = durationCumulative t i := by
  rw [kernelTimes,Bost.An.Rows.extendT,ite_eq_right (by omega),ite_eq_left (by omega)]
  exact Bost.An.Rows.time_pos (kernelCutTimes t) i

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq X] in
theorem normalizedHaarWindow_getElem {m l : ℕ} (o : X) (oldLabels : Fin (l+1) → X)
    (old : Fin l → ℝ) (v : ℤ → ℝ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (i : Fin m) :
    let p := normalizedWindow (labelKey o oldLabels u) old t
    have hn : l+i.val < p.cuts.length := by
      simp only [p,normalizedWindow,List.length_append,List.length_ofFn,length_starts]
      omega
    p.cuts[l+i.val] = (kernelTimes v t i.val-(∑ j, (t j:ℝ)),
      (groupEndpoint (m+1) u)⁻¹ • addedLabels o u i) := by
  intro p hn
  let k := labelKey o oldLabels u
  let T := Segments.length (List.ofFn fun j => (t j,k.1 j))
  let cs : List (ℝ × X) := List.ofFn fun j => (old j-T,k.2.1 j.succ)
  let us : Segments X := List.ofFn fun j => (t j,k.2.2 j)
  have h := List.getElem_append_right' cs (l₂ := starts (-T) us)
    (i := i.val) (by simpa only [length_starts,us,List.length_ofFn] using i.isLt)
  have hlen : cs.length = l := List.length_ofFn
  simp only [hlen,add_comm i.val l] at h
  change (cs ++ starts (-T) us)[l+i.val]'(by rw [List.length_append,hlen,length_starts]; simpa only [us,List.length_ofFn] using Nat.add_lt_add_left i.isLt l) = _
  rw [← h,getElem_starts (-T) us i.val (by simpa only [us,List.length_ofFn] using i.isLt)]
  have hT : T = ∑ j, (t j:ℝ) := by simp [T,Segments.length,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have hsum : Segments.length (us.take i.val) = kernelTimes v t i.val := by
    rw [show us = List.ofFn (fun j => (t j,k.2.2 j)) from rfl,
      sum_take_durations t (fun j => k.2.2 j) i.val i.isLt.le]
    by_cases hi : i.val = 0
    · simp [hi,kernelTimes,Bost.An.Rows.extendT]
    · let j : Fin m := ⟨i.val-1,by omega⟩
      have hj : (j.val:ℤ)+1 = i.val := by dsimp [j]; omega
      have he : Finset.univ.filter (fun r : Fin m => r.val < i.val) = Finset.Iic j := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic,Fin.le_def,j]
        omega
      rw [← hj,kernelTimes_eq_cumulative,he,durationCumulative]
  rw [hT,hsum]
  simp only [us,List.getElem_ofFn,k,labelKey]
  congr 1
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem normalizedHaarWindow_profile {m l : ℕ} (o a : X) (oldLabels : Fin (l+1) → X)
    (old : Fin l → ℝ) (v w : ℤ → ℝ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (x : History G) (hw : Monotone w) (hw₀ : w 0 = 0)
    (hT : 1 ≤ ∑ j, (t j:ℝ))
    (hstart : ∀ i : Fin m, w ((i.val:ℤ)-m) = kernelTimes v t i.val-(∑ j, (t j:ℝ)))
    (hlabels : ∀ i : Fin m, x.b ((i.val:ℤ)-m+1) • o = addedLabels o u i) :
    let p := normalizedWindow (labelKey o oldLabels u) old t
    let c := groupEndpoint (m+1) u
    ∀ᵐ s ∂volume, s ∈ Ioo (-1:ℝ) 0 →
      Bost.An.Cn.ev (cosetIndicator o a c) (Bost.An.Cn.stepP w x.b (w 0) s) = labelTest a (p.sample s) := by
  classical
  intro p c
  have hm : 0 < m := by
    by_contra! hm
    have hz : m = 0 := by omega
    subst m
    simp only [Fin.sum_univ_zero] at hT
    linarith
  rw [hw₀]
  refine ((Set.countable_range w).ae_notMem volume).mono fun s hne hs => ?_
  let next (i : Fin m) : ℤ := (i.val:ℤ)-m+1
  let Q := Finset.univ.filter (fun i : Fin m => s < w (next i))
  let e : Fin m := ⟨m-1,by omega⟩
  have he₀ : next e = 0 := by dsimp [next,e]; omega
  have hQ : Q.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he₀,hw₀]; exact hs.2⟩⟩
  let i := Q.min' hQ
  have hi : i ∈ Q := Q.min'_mem hQ
  have hright := (Finset.mem_filter.mp hi).2
  have hleft : w ((i.val:ℤ)-m) < s := by
    by_cases h : i.val = 0
    · rw [hstart,h]
      simp [kernelTimes,Bost.An.Rows.extendT]
      linarith [hs.1]
    · let j : Fin m := ⟨i.val-1,by omega⟩
      have hj : next j = (i.val:ℤ)-m := by dsimp [next,j]; omega
      have hji : j < i := by change i.val-1 < i.val; omega
      have hle : w (next j) ≤ s := by
        by_contra! hlt
        exact hji.not_ge (Q.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩))
      rw [← hj]
      exact lt_of_le_of_ne hle (fun hh => hne ⟨next j,hh⟩)
  have hsize : p.cuts.length = l+m := by
    simp only [p,normalizedWindow,List.length_append,List.length_ofFn,length_starts]
  have hin : l+i.val < p.cuts.length := by rw [hsize]; omega
  have hsample : p.sample s = c⁻¹ • addedLabels o u i := by
    have hcut := normalizedHaarWindow_getElem o oldLabels old v u t i
    change p.cuts[l+i.val] = _ at hcut
    rw [sample_eq_cut p.initial p.cuts s (l+i.val) hin,hcut]
    · rw [hcut,← hstart i]
      exact hleft.le
    · intro n hn hn'
      let j : Fin m := ⟨n-l,by rw [hsize] at hn; omega⟩
      have hnj : n = l+j.val := by dsimp [j]; omega
      have hg := normalizedHaarWindow_getElem o oldLabels old v u t j
      change p.cuts[l+j.val] = _ at hg
      have hidx (k : ℕ) (hk : k < p.cuts.length) (e : k = l+j.val) : p.cuts[k] = p.cuts[l+j.val]'(by rw [← e]; exact hk) := by
        subst k; rfl
      rw [hidx n hn hnj,hg,← hstart j]
      exact hright.trans_le (hw (by dsimp [next,j]; omega))
  rw [Bost.An.Cn.step_segment x.tame hw 0 s ((i.val:ℤ)-m)
    (by simpa only [zero_add] using hleft) (by simpa only [zero_add] using hright.le),hsample]
  simp only [cosetIndicator,labelTest,mul_smul,hlabels i]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
omit [DecidableEq X] in
theorem normalizedHaarWindow_cutLabels {m l : ℕ} (o : X) (oldLabels : Fin (l+1) → X)
    (old : Fin l → ℝ) (x : History G) (v : ℤ → ℝ) (u : Fin (m+1) → HaarLabel G)
    (t : Fin m → NNReal) (i : ℤ) (hi : 0 < i) (him : i < m) :
    let p := normalizedWindow (labelKey o oldLabels u) old t
    let h := groupEndpoint (m+1) u
    (kernelTimes v t i-(∑ j, (t j:ℝ)),h⁻¹ • (kernelLabels x u i • o),
      h⁻¹ • (kernelLabels x u (i+1) • o)) ∈ cutLabels p.initial p.cuts := by
  intro p h
  let a : Fin m := ⟨i.toNat,by omega⟩
  let b : Fin m := ⟨a.val-1,by omega⟩
  have ha : (a.val:ℤ) = i := by dsimp [a]; omega
  have hb : (b.val:ℤ)+1 = i := by dsimp [b]; omega
  have hCut := normalizedWindow_cutLabels (labelKey o oldLabels u) old t a (by dsimp [a]; omega)
  change (durationCumulative t b-(∑ j, (t j:ℝ)),h⁻¹ • addedLabels o u b,h⁻¹ • addedLabels o u a) ∈
    cutLabels p.initial p.cuts at hCut
  rw [← kernelTimes_eq_cumulative v t b,← kernelLabels_eq_added o x u b,← kernelLabels_eq_added o x u a,
    ha,hb] at hCut
  exact hCut

end Bost.LocallyCompact.HaarWords

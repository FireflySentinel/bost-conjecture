module

public import Bost.Index.WindowErase

@[expose] public section

noncomputable section
open Set Function
open scoped Classical

namespace Bost.Index

open Bost.LocallyCompact Timeline Bost.An Bost.An.Gr Bost.An.Ops

variable {X : Type*} [DecidableEq X]

def chartLabel (p : Timeline X) (i : ℤ) : X :=
  let n := p.cuts.length
  if 0 < (n:ℤ)+i then
    (p.cuts[min n ((n:ℤ)+i).toNat - 1]?.getD (0,p.initial)).2
  else p.initial

def chartClock (p : Timeline X) (i : ℤ) : ℝ :=
  let n := p.cuts.length
  if 0 ≤ i then (if i = 0 then 0 else i+10)
  else if -(n:ℤ) ≤ i then (p.cuts[(i+n).toNat]?.getD (0,p.initial)).1
  else i+n + min (-1:ℝ) ((p.cuts[0]?).getD (0,p.initial)).1

omit [DecidableEq X] in
theorem chartClock_zero (p : Timeline X) : chartClock p 0 = 0 := by simp [chartClock]

omit [DecidableEq X] in
theorem chartClock_at_cut (p : Timeline X) (i : ℕ) (hi : i < p.cuts.length) :
    chartClock p ((i:ℤ)-p.cuts.length) = p.cuts[i].1 := by
  simp only [chartClock]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show ((i:ℤ)-p.cuts.length+p.cuts.length).toNat = i by omega,
    List.getElem?_eq_getElem hi,Option.getD_some]

omit [DecidableEq X] in
theorem chartLabel_before_cut (p : Timeline X) (i : ℕ) (hi : i ≤ p.cuts.length) :
    chartLabel p ((i:ℤ)-p.cuts.length) = beforeWindowCut (windowCoordinates p.initial p) i := by
  have he : (p.cuts.length:ℤ)+((i:ℤ)-p.cuts.length) = i := by omega
  rw [chartLabel,he]
  cases i with
  | zero => simp [beforeWindowCut,windowCoordinates]
  | succ i =>
    rw [ite_eq_left (by omega)]
    simp only [Int.toNat_natCast,min_eq_right hi,Nat.succ_sub_one,beforeWindowCut,ite_eq_right (Nat.succ_ne_zero _),windowCoordinates]

omit [DecidableEq X] in
theorem chartLabel_after_cut (p : Timeline X) (i : ℕ) (hi : i < p.cuts.length) :
    chartLabel p ((i:ℤ)-p.cuts.length+1) = p.cuts[i].2 := by
  have he : (p.cuts.length:ℤ)+((i:ℤ)-p.cuts.length+1) = i+1 := by omega
  rw [chartLabel,he,ite_eq_left (by omega)]
  have hNat : ((i:ℤ)+1).toNat = i+1 := by omega
  rw [hNat,min_eq_right (by omega : i+1 ≤ p.cuts.length),Nat.add_sub_cancel,List.getElem?_eq_getElem hi,Option.getD_some]

omit [DecidableEq X] in
theorem chartLabel_early (p : Timeline X) {i : ℤ} (hi : i ≤ -(p.cuts.length:ℤ)) :
    chartLabel p i = p.initial := by
  exact ite_eq_right (by omega)

omit [DecidableEq X] in
theorem chartLabel_future (p : Timeline X) {i : ℤ} (hi : 0 ≤ i) :
    chartLabel p i = chartLabel p 0 := by
  by_cases h : p.cuts.length = 0
  · have hnil := List.length_eq_zero_iff.mp h
    simp [chartLabel,hnil]
  · have hm : 0 < p.cuts.length := by omega
    have ht : p.cuts.length ≤ ((p.cuts.length:ℤ)+i).toNat := by omega
    simp [chartLabel,min_eq_left ht,hm,show (0:ℤ) < p.cuts.length+i by omega]

omit [DecidableEq X] in
theorem chartLabel_finiteJumps (p : Timeline X) : FiniteJumps (chartLabel p) := by
  refine (Set.finite_Ico (-(p.cuts.length:ℤ)) (0:ℤ)).subset ?_
  intro i hi
  refine ⟨?_,?_⟩
  · by_contra! h
    exact hi ((chartLabel_early p (by omega : i ≤ -(p.cuts.length:ℤ))).trans
      (chartLabel_early p (by omega : i+1 ≤ -(p.cuts.length:ℤ))).symm)
  · by_contra! h
    exact hi ((chartLabel_future p h).trans (chartLabel_future p (by omega : 0 ≤ i+1)).symm)

def chartMarks (p : Timeline X) (r : Finset ℕ) : Finset ℤ := r.image (fun i : ℕ => (i:ℤ)-p.cuts.length)

omit [DecidableEq X] in
theorem chartClock_openCuts (p : Timeline X) (hs : p.cuts.Pairwise (fun c d => c.1 < d.1))
    (hNeg : ∀ c ∈ p.cuts, c.1 < 0) : OpenCuts (chartClock p) := by
  let n := p.cuts.length
  have hlen : p.cuts.length = n := rfl
  refine ⟨strictMono_int_of_lt_succ (fun i => ?_),⟨-(n:ℤ)-2,?_⟩⟩
  · by_cases hi : 0 ≤ i
    · by_cases h : i = 0
      · subst i
        norm_num [chartClock]
      · simp only [chartClock,ite_eq_left hi,ite_eq_right h,ite_eq_left (by omega : 0 ≤ i+1),ite_eq_right (by omega : i+1 ≠ 0)]
        push_cast
        linarith
    · by_cases h₁ : i+1 = 0
      · rw [h₁,chartClock_zero]
        by_cases h₂ : -(n:ℤ) ≤ i
        · let j := (i+n).toNat
          have hj : j < n := by dsimp [j]; omega
          have he : i = (j:ℤ)-n := by dsimp [j]; omega
          have hlt : p.cuts[j]'hj ∈ p.cuts := List.getElem_mem hj
          rw [he,chartClock_at_cut p j hj]
          exact hNeg _ hlt
        · rw [chartClock,ite_eq_right hi,ite_eq_right h₂]
          have hlt : (i:ℝ)+n < 0 := by exact_mod_cast (show i+(n:ℤ) < 0 by omega)
          linarith [min_le_left (-1:ℝ) ((p.cuts[0]?).getD (0,p.initial)).1]
      · by_cases h₂ : -(n:ℤ) ≤ i
        · let j := (i+n).toNat
          have hj : j+1 < n := by dsimp [j]; omega
          have he : i = (j:ℤ)-n := by dsimp [j]; omega
          have he' : i+1 = ((j+1:ℕ):ℤ)-n := by dsimp [j]; omega
          rw [he,chartClock_at_cut p j (by omega),show (j:ℤ)-n+1 = ((j+1:ℕ):ℤ)-n by omega,
            chartClock_at_cut p (j+1) hj]
          exact (List.pairwise_iff_getElem.mp hs) j (j+1) (by omega) hj (by omega)
        · by_cases h₃ : -(n:ℤ) ≤ i+1
          · have he : i+1 = (0:ℤ)-n := by omega
            have hn : 0 < n := by omega
            have he₀ : chartClock p (0-(n:ℤ)) = p.cuts[0].1 := by simpa only [Nat.cast_zero] using chartClock_at_cut p 0 hn
            rw [he,he₀,chartClock,ite_eq_right hi,ite_eq_right h₂]
            rw [List.getElem?_eq_getElem hn,Option.getD_some]
            have he' : (i:ℝ)+n = -1 := by exact_mod_cast (show i+(n:ℤ) = -1 by omega)
            linarith [min_le_right (-1:ℝ) p.cuts[0].1]
          · simp only [chartClock,hlen,ite_eq_right hi,ite_eq_right h₂,ite_eq_right (by omega : ¬0 ≤ i+1),ite_eq_right h₃]
            push_cast
            linarith
  · rw [chartClock_zero,chartClock,ite_eq_right (by omega : ¬0 ≤ -(n:ℤ)-2),ite_eq_right (by omega : ¬-(n:ℤ) ≤ -(n:ℤ)-2)]
    push_cast
    linarith [min_le_left (-1:ℝ) ((p.cuts[0]?).getD (0,p.initial)).1]

def eraseCut (p : Timeline X) (r : ℕ) : Timeline X := ⟨p.initial,p.cuts.eraseIdx r⟩

omit [DecidableEq X] in
theorem eraseCut_length (p : Timeline X) {r : ℕ} (hr : r < p.cuts.length) :
    (eraseCut p r).cuts.length+1 = p.cuts.length := List.length_eraseIdx_add_one hr

omit [DecidableEq X] in
theorem chartLabel_eraseCut (p : Timeline X) {r : ℕ} (hr : r < p.cuts.length)
    (h : beforeWindowCut (windowCoordinates p.initial p) r = p.cuts[r].2) :
    chartLabel (eraseCut p r) = eraseClock ((r:ℤ)-p.cuts.length) (chartLabel p) := by
  let q := eraseCut p r
  let k : ℤ := (r:ℤ)-p.cuts.length
  have hlen : q.cuts.length+1 = p.cuts.length := eraseCut_length p hr
  have hk : k < 0 := by dsimp [k]; omega
  have hEq : ∀ (i : ℤ), i ≤ 0 → chartLabel q i = eraseClock k (chartLabel p) i := by
    intro i hi
    by_cases h0 : i ≤ -(q.cuts.length:ℤ)
    · rw [chartLabel_early q h0]
      unfold eraseClock
      split_ifs with hK
      · rw [chartLabel_early p (by omega : i-1 ≤ -(p.cuts.length:ℤ))]
        rfl
      · have he : i = -(q.cuts.length:ℤ) ∧ r = 0 := by dsimp [k] at hK; omega
        have hIdx : i = (0:ℤ)-p.cuts.length+1 := by omega
        have he₀ : chartLabel p (0-(p.cuts.length:ℤ)+1) = p.cuts[0].2 := by simpa only [Nat.cast_zero] using chartLabel_after_cut p 0 (by omega)
        rw [hIdx,he₀]
        have h' := he.2
        subst r
        exact h
    · let j := ((q.cuts.length:ℤ)+i).toNat
      have hj : 0 < j := by dsimp [j]; omega
      have hj' : j ≤ q.cuts.length := by dsimp [j]; omega
      have he : i = (j:ℤ)-q.cuts.length := by dsimp [j]; omega
      rw [he,chartLabel_before_cut q j hj']
      have hbefore : beforeWindowCut (windowCoordinates q.initial q) j = (q.cuts[j-1]?.getD (0,q.initial)).2 := by
        simp [beforeWindowCut,windowCoordinates,show j ≠ 0 by omega]
      rw [hbefore]
      unfold eraseClock
      by_cases hK : (j:ℤ)-q.cuts.length ≤ k
      · have hjr : j-1 < r := by dsimp [k] at hK; omega
        rw [ite_eq_left hK,show (j:ℤ)-q.cuts.length-1 = (j:ℤ)-p.cuts.length by omega,chartLabel_before_cut p j (by omega)]
        simp only [beforeWindowCut,show j ≠ 0 by omega,ite_false,windowCoordinates]
        rw [show q.cuts = p.cuts.eraseIdx r from rfl,List.getElem?_eraseIdx_of_lt hjr]
        rfl
      · rw [ite_eq_right hK,show (j:ℤ)-q.cuts.length = ((j+1:ℕ):ℤ)-p.cuts.length by omega,chartLabel_before_cut p (j+1) (by omega)]
        simp only [beforeWindowCut,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,windowCoordinates]
        by_cases hJ : j = r
        · rw [hJ] at hj
          rw [hJ]
          rw [show q.cuts = p.cuts.eraseIdx r from rfl,List.getElem?_eraseIdx_of_lt (by omega : r-1 < r)]
          change (p.cuts[r-1]?.getD (0,p.initial)).2 = (p.cuts[r]?.getD (0,p.initial)).2
          simpa only [beforeWindowCut,ite_eq_right (show r ≠ 0 by omega),windowCoordinates,List.getElem?_eq_getElem hr,Option.getD_some] using h
        · have hJ' : r ≤ j-1 := by dsimp [k] at hK; omega
          rw [show q.cuts = p.cuts.eraseIdx r from rfl,List.getElem?_eraseIdx_of_ge hJ',Nat.sub_add_cancel hj]
          rfl
  funext i
  by_cases hi : i ≤ 0
  · exact hEq i hi
  · rw [chartLabel_future q (i:=i) (by omega),hEq 0 le_rfl]
    simp only [eraseClock,ite_eq_right (by omega : ¬(0:ℤ) ≤ k),ite_eq_right (by dsimp [k] at *; omega : ¬i ≤ (r:ℤ)-p.cuts.length)]
    exact (chartLabel_future p (i:=i) (by omega)).symm

omit [DecidableEq X] in
theorem chartClock_tail (p : Timeline X) {i : ℤ} (hi : i < -(p.cuts.length:ℤ))
    (hpos : ∀ c ∈ p.cuts, -1 < c.1) :
    chartClock p i = (i:ℝ)+p.cuts.length-1 := by
  have hmin : min (-1:ℝ) ((p.cuts[0]?).getD (0,p.initial)).1 = -1 := by
    cases h : p.cuts[0]? with
    | none => simp
    | some c =>
      have hc : c ∈ p.cuts := List.mem_of_getElem? h
      exact min_eq_left (hpos _ hc).le
  simp only [chartClock,ite_eq_right (by omega : ¬0 ≤ i),ite_eq_right (by omega : ¬-(p.cuts.length:ℤ) ≤ i),hmin]
  ring

omit [DecidableEq X] in
theorem chartClock_nonnegative (p : Timeline X) {i : ℤ} (hi : 0 ≤ i) :
    chartClock p i = if i = 0 then (0:ℝ) else (i:ℝ)+10 := ite_eq_left hi

omit [DecidableEq X] in
theorem chartClock_eraseCut (p : Timeline X) {r : ℕ} (hr : r < p.cuts.length)
    (hpos : ∀ c ∈ p.cuts, -1 < c.1) :
    chartClock (eraseCut p r) = eraseClock ((r:ℤ)-p.cuts.length) (chartClock p) := by
  let q := eraseCut p r
  let k : ℤ := (r:ℤ)-p.cuts.length
  have hlen : q.cuts.length+1 = p.cuts.length := eraseCut_length p hr
  have hk : k < 0 := by dsimp [k]; omega
  have hpos' : ∀ c ∈ q.cuts, -1 < c.1 := fun c hc => hpos c ((List.eraseIdx_sublist _ _).subset hc)
  funext i
  by_cases hi : 0 ≤ i
  · rw [show eraseClock k (chartClock p) i = chartClock p i from ite_eq_right (by omega),
      chartClock_nonnegative q hi,chartClock_nonnegative p hi]
  · by_cases h₀ : i < -(q.cuts.length:ℤ)
    · rw [chartClock_tail q h₀ hpos']
      have hK : i ≤ k := by dsimp [k]; omega
      rw [show eraseClock k (chartClock p) i = chartClock p (i-1) from ite_eq_left hK,
        chartClock_tail p (by omega) hpos]
      push_cast
      have hlen' : (q.cuts.length:ℝ)+1 = p.cuts.length := by exact_mod_cast hlen
      linarith
    · let j := ((q.cuts.length:ℤ)+i).toNat
      have hj : j < q.cuts.length := by dsimp [j]; omega
      have he : i = (j:ℤ)-q.cuts.length := by dsimp [j]; omega
      rw [he,chartClock_at_cut q j hj]
      unfold eraseClock
      by_cases hK : (j:ℤ)-q.cuts.length ≤ k
      · have hjr : j < r := by dsimp [k] at hK; omega
        rw [ite_eq_left hK,show (j:ℤ)-q.cuts.length-1 = (j:ℤ)-p.cuts.length by omega,chartClock_at_cut p j (by omega)]
        exact congrArg Prod.fst (List.getElem_eraseIdx_of_lt hj hjr)
      · have hjr : r ≤ j := by dsimp [k] at hK; omega
        rw [ite_eq_right hK,show (j:ℤ)-q.cuts.length = ((j+1:ℕ):ℤ)-p.cuts.length by omega,
          chartClock_at_cut p (j+1) (by omega)]
        exact congrArg Prod.fst (List.getElem_eraseIdx_of_ge hj hjr)

omit [DecidableEq X] in
theorem chart_head_drop (x : X) (a : ℝ × X) (cs : List (ℝ × X)) :
    let p : Timeline X := ⟨x,a::cs⟩
    let q : Timeline X := ⟨a.2,cs⟩
    ∀ i : ℤ, -(p.cuts.length:ℤ) < i → i ≤ 0 →
      chartLabel p i = chartLabel q i ∧ chartClock p i = chartClock q i := by
  intro p q i hi hi₀
  have hp : p.cuts.length = q.cuts.length+1 := rfl
  let j := ((q.cuts.length:ℤ)+i).toNat
  have hj : j ≤ q.cuts.length := by dsimp [j]; omega
  have he : i = (j:ℤ)-q.cuts.length := by dsimp [j]; omega
  have he' : i = ((j+1:ℕ):ℤ)-p.cuts.length := by omega
  constructor
  · rw [he',chartLabel_before_cut p (j+1) (by omega),
      show ((j+1:ℕ):ℤ)-p.cuts.length = (j:ℤ)-q.cuts.length by omega,chartLabel_before_cut q j hj]
    generalize hJ : j = r at hj ⊢
    cases r with
    | zero => rfl
    | succ j =>
      have hlt : j < cs.length := by change j+1 ≤ cs.length at hj; omega
      simp [p,q,beforeWindowCut,windowCoordinates,List.getElem?_eq_getElem hlt]
  · by_cases h0 : i = 0
    · rw [h0,chartClock_zero,chartClock_zero]
    · have hlt : j < q.cuts.length := by omega
      rw [he',chartClock_at_cut p (j+1) (by omega),
        show ((j+1:ℕ):ℤ)-p.cuts.length = (j:ℤ)-q.cuts.length by omega,chartClock_at_cut q j hlt]
      rfl

omit [DecidableEq X] in
theorem chart_head_drop_past (_x : X) (a : ℝ × X) (cs : List (ℝ × X)) :
    let q : Timeline X := ⟨a.2,cs⟩
    chartClock q (-(cs.length:ℤ)-1) ≤ -1 := by
  intro q
  change (if 0 ≤ -(cs.length:ℤ)-1 then _ else if -(cs.length:ℤ) ≤ -(cs.length:ℤ)-1 then _ else _) ≤ -1
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  push_cast
  linarith [min_le_left (-1:ℝ) ((cs[0]?).getD (0,a.2)).1]

theorem reduceWindow_erase_redundant (a b : ℝ) (p : Timeline X) {r : ℕ} (hr : r < p.cuts.length)
    (htime : ∀ c ∈ p.cuts, c.1 ∈ Ioo a b)
    (he : beforeWindowCut (windowCoordinates p.initial p) r = p.cuts[r].2) :
    reduceWindow a b (eraseCut p r) = reduceWindow a b p := by
  cases p with
  | mk x cs =>
    induction cs generalizing x r with
    | nil => simp at hr
    | cons c cs ih =>
      rcases c with ⟨t,y⟩
      have hT := htime (t,y) List.mem_cons_self
      have hCs : ∀ c ∈ cs, c.1 ∈ Ioo a b := fun c hc => htime c (List.mem_cons_of_mem _ hc)
      cases r with
      | zero =>
        simp only [beforeWindowCut,windowCoordinates,ite_true,List.getElem_cons_zero] at he
        subst y
        simp [reduceWindow,eraseCut,reduceWindowCuts,not_le.mpr hT.1,not_le.mpr hT.2]
      | succ r =>
        have hlt : r < cs.length := by simpa using hr
        have htail : beforeWindowCut (windowCoordinates y (⟨y,cs⟩ : Timeline X)) r = cs[r].2 := by
          cases r with
          | zero => simpa [beforeWindowCut,windowCoordinates] using he
          | succ r =>
            have hlt' : r < cs.length := by omega
            simpa [beforeWindowCut,windowCoordinates,List.getElem?_eq_getElem hlt'] using he
        have hq := ih (x:=y) (r:=r) hlt hCs htail
        simp only [reduceWindow,eraseCut,List.eraseIdx_cons_succ] at hq ⊢
        simp only [reduceWindowCuts,ite_eq_right (not_le.mpr hT.1),ite_eq_right (not_le.mpr hT.2)]
        split_ifs with h₂
        · subst y; exact hq
        · rw [hq]

omit [DecidableEq X] in
theorem windowMarks_card_iff {I : Finset ℤ} {v : ℤ → ℝ} (hv : StrictMono v)
    (q : Timeline X) (hq : q.cuts.Pairwise (fun c d => c.1 < d.1)) :
    (windowMarks I v (windowCoordinates q.initial q)).card = I.card ↔
      ∀ i ∈ I, ∃ r < q.cuts.length, v i = (q.cuts[r]?.getD (0,q.initial)).1 := by
  let W := windowCoordinates q.initial q
  let N := windowMarks I v W
  let c := fun r => (W.2.2 r).1
  have hc : Set.InjOn c (Finset.range q.cuts.length : Set ℕ) := by
    intro r hr s hs he
    have hr' : r < q.cuts.length := Finset.mem_range.mp hr
    have hs' : s < q.cuts.length := Finset.mem_range.mp hs
    have he' : q.cuts[r].1 = q.cuts[s].1 := by
      simpa only [c,W,windowCoordinates,List.getElem?_eq_getElem hr',List.getElem?_eq_getElem hs',Option.getD_some] using he
    rcases lt_trichotomy r s with h|h|h
    · exact False.elim ((ne_of_lt ((List.pairwise_iff_getElem.mp hq) r s hr' hs' h)) he')
    · exact h
    · exact False.elim ((ne_of_lt ((List.pairwise_iff_getElem.mp hq) s r hs' hr' h)) he'.symm)
  have hsub : N.image c ⊆ I.image v := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_,i,hi,he⟩ := (mem_windowMarks I v W r).mp hr
    exact Finset.mem_image.mpr ⟨i,hi,he⟩
  have hC : (N.image c).card = N.card :=
    Finset.card_image_of_injOn (hc.mono fun r hr => Finset.mem_range.mpr ((mem_windowMarks I v W r).mp hr).1)
  have hI : (I.image v).card = I.card := Finset.card_image_of_injective _ hv.injective
  constructor
  · intro hh i hi
    have he : N.image c = I.image v := Finset.eq_of_subset_of_card_le hsub (by rw [hC,hI]; exact le_of_eq hh.symm)
    obtain ⟨r,hr,he'⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_image_of_mem v hi : v i ∈ N.image c)
    exact ⟨r,((mem_windowMarks I v W r).mp hr).1,he'.symm⟩
  · intro h
    have hc' : Set.InjOn c (Iio W.2.1) := hc.mono fun r hr => Finset.mem_range.mpr hr
    exact windowMarks_card_eq I v W hv.injective.injOn hc' h

omit [DecidableEq X] in
theorem windowMarks_congr_image {I J : Finset ℤ} {v w : ℤ → ℝ}
    (h : I.image v = J.image w) (q : Timeline X) :
    windowMarks I v (windowCoordinates q.initial q) = windowMarks J w (windowCoordinates q.initial q) := by
  ext i
  simp only [mem_windowMarks]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem v hj : v j ∈ J.image w)
    exact ⟨hi,k,hk,e.trans he⟩
  · rintro ⟨hi,j,hj,he⟩
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem w hj : w j ∈ I.image v)
    exact ⟨hi,k,hk,e.trans he⟩

theorem reduced_cut_time (p : Timeline X) {i : ℕ} (hi : i < (reduceWindow (-1) 0 p).cuts.length) :
    ((reduceWindow (-1) 0 p).cuts[i]).1 ∈ Ioo (-1:ℝ) 0 :=
  cut_mem_Ioo_of_reduceWindowCuts _ _ _ _ (List.getElem_mem hi)

theorem reduceWindow_eq_of_changes (a b : ℝ) (p : Timeline X)
    (ht : ∀ c ∈ p.cuts, c.1 ∈ Ioo a b)
    (hc : ∀ r (hr : r < p.cuts.length), beforeWindowCut (windowCoordinates p.initial p) r ≠ p.cuts[r].2) :
    reduceWindow a b p = p := by
  cases p with
  | mk x cs =>
    induction cs generalizing x with
    | nil => rfl
    | cons c cs ih =>
      rcases c with ⟨t,y⟩
      have hT := ht (t,y) List.mem_cons_self
      have hN : x ≠ y := hc 0 (by simp)
      have hTail (r : ℕ) (hr : r < cs.length) :
          beforeWindowCut (windowCoordinates y (⟨y,cs⟩ : Timeline X)) r ≠ cs[r].2 := by
        have he := hc (r+1) (by simp; omega)
        cases r with
        | zero => simpa [beforeWindowCut,windowCoordinates] using he
        | succ r =>
          have hlt : r < cs.length := by omega
          simpa [beforeWindowCut,windowCoordinates,List.getElem?_eq_getElem hlt] using he
      have hq := ih y (fun c hc => ht c (List.mem_cons_of_mem _ hc)) hTail
      change reduceWindowCuts a b x ((t,y)::cs) = _
      rw [reduceWindowCuts,ite_eq_right (not_le.mpr hT.1),ite_eq_right (not_le.mpr hT.2),ite_eq_right hN]
      change (⟨x,(t,y)::(reduceWindow a b ⟨y,cs⟩).cuts⟩ : Timeline X) = _
      rw [hq]

omit [DecidableEq X] in
theorem cutLabel_mem_at (p : Timeline X) {r : ℕ} (hr : r < p.cuts.length) :
    (p.cuts[r].1,beforeWindowCut (windowCoordinates p.initial p) r,p.cuts[r].2) ∈ cutLabels p.initial p.cuts := by
  have h := List.getElem_mem (show r < (cutLabels p.initial p.cuts).length by simpa only [length_cutLabels] using hr)
  rw [cutLabels_getElem p.initial p.initial p.cuts r hr] at h
  simpa only [windowCoordinates,List.getElem?_eq_getElem hr,Option.getD_some,afterWindowCut] using h

theorem redundant_not_visible (p : Timeline X) (hs : p.cuts.Pairwise (fun c d => c.1 < d.1))
    {r : ℕ} (hr : r < p.cuts.length)
    (he : beforeWindowCut (windowCoordinates p.initial p) r = p.cuts[r].2) :
    ¬ ∃ s, ∃ hs' : s < (reduceWindow (-1) 0 p).cuts.length, (reduceWindow (-1) 0 p).cuts[s].1 = p.cuts[r].1 := by
  intro hn
  obtain ⟨s,hs',hEq⟩ := hn
  let q := reduceWindow (-1) 0 p
  let d := (q.cuts[s].1,beforeWindowCut (windowCoordinates q.initial q) s,q.cuts[s].2)
  have hd := (mem_cutLabels_reduceWindow (-1) 0 p (hs.imp fun h => h.le) d).mp (cutLabel_mem_at q hs')
  have hh := cutLabels_uniqueAtTime p.initial p.cuts hs hd.1 (cutLabel_mem_at p hr) hEq
  have hEq' := congrArg Prod.snd hh
  exact hd.2.2.2 (by rw [show d.2 = (beforeWindowCut (windowCoordinates p.initial p) r,p.cuts[r].2) from hEq']; exact he)

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Timeline

variable {X D : Type*} [DecidableEq X] [NormedRing D] [NormedAlgebra ℝ D]

def canonicalRead (f : Form X D) (p : Timeline X) (I : Finset ℤ) : D :=
  let q := reduceWindow (-1) 0 p
  let J := windowMarks I (chartClock p) (windowCoordinates q.initial q)
  if J.card = I.card then f (chartLabel q) (chartClock q) (chartMarks q J) else 0

theorem windowMarks_all_recent' {p : Timeline X} {I : Finset ℤ}
    (hs : p.cuts.Pairwise (fun c d => c.1 < d.1)) (hNeg : ∀ c ∈ p.cuts, c.1 < 0) :
    (windowMarks I (chartClock p) (windowCoordinates (reduceWindow (-1) 0 p).initial (reduceWindow (-1) 0 p))).card = I.card →
    ∀ i ∈ I, -1 < chartClock p i := by
  intro h i hi
  let q := reduceWindow (-1) 0 p
  have hq : q.cuts.Pairwise (fun c d => c.1 < d.1) := pairwise_reduceWindowCuts _ _ _ _ hs
  obtain ⟨r,hr,he⟩ := (windowMarks_card_iff (chartClock_openCuts p hs hNeg).strict q hq).mp h i hi
  rw [he,List.getElem?_eq_getElem hr,Option.getD_some]
  exact (reduced_cut_time p hr).1

omit [NormedAlgebra ℝ D] in
theorem canonicalRead_badMark (f : Form X D) (p : Timeline X)
    (hs : p.cuts.Pairwise (fun c d => c.1 < d.1)) (hNeg : ∀ c ∈ p.cuts, c.1 < 0)
    {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) (h : chartClock p i ≤ -1) :
    canonicalRead f p I = 0 := by
  unfold canonicalRead
  rw [ite_eq_right]
  intro he
  exact h.not_gt (windowMarks_all_recent' hs hNeg he i hi)

omit [NormedAlgebra ℝ D] in
theorem canonicalRead_congr (f : Form X D) {p q : Timeline X} {I J : Finset ℤ}
    (h : reduceWindow (-1) 0 p = reduceWindow (-1) 0 q)
    (he : I.image (chartClock p) = J.image (chartClock q)) (hCard : I.card = J.card) :
    canonicalRead f p I = canonicalRead f q J := by
  dsimp only [canonicalRead]
  rw [h,windowMarks_congr_image he,hCard]

omit [DecidableEq X] in
theorem chartClock_early_le (p : Timeline X) {i : ℤ} (hi : i < -(p.cuts.length:ℤ)) :
    chartClock p i ≤ -1 := by
  rw [chartClock,ite_eq_right (by omega),ite_eq_right (by omega)]
  have h : (i:ℝ)+p.cuts.length ≤ -1 := by exact_mod_cast (show i+(p.cuts.length:ℤ) ≤ -1 by omega)
  linarith [min_le_left (-1:ℝ) ((p.cuts[0]?).getD (0,p.initial)).1]

omit [DecidableEq X] in
theorem chartMarks_recover (p : Timeline X) {I : Finset ℤ}
    (hs : p.cuts.Pairwise (fun c d => c.1 < d.1)) (hNeg : ∀ c ∈ p.cuts, c.1 < 0)
    (hI : ∀ i ∈ I, i < 0) (ht : ∀ i ∈ I, -1 < chartClock p i) :
    chartMarks p (windowMarks I (chartClock p) (windowCoordinates p.initial p)) = I ∧
      (windowMarks I (chartClock p) (windowCoordinates p.initial p)).card = I.card := by
  have hv := (chartClock_openCuts p hs hNeg).strict
  have hI' (i : ℤ) (hi : i ∈ I) : -(p.cuts.length:ℤ) ≤ i :=
    le_of_not_gt fun h => (chartClock_early_le p h).not_gt (ht i hi)
  have hRe (i : ℤ) (hi : i ∈ I) : ∃ r, ∃ hr : r < p.cuts.length,
      i = (r:ℤ)-p.cuts.length ∧ chartClock p i = p.cuts[r].1 := by
    let r := (i+p.cuts.length).toNat
    have hr : r < p.cuts.length := by dsimp [r]; have := hI i hi; have := hI' i hi; omega
    have e : i = (r:ℤ)-p.cuts.length := by dsimp [r]; have := hI' i hi; omega
    exact ⟨r,hr,e,by rw [e,chartClock_at_cut p r hr]⟩
  constructor
  · ext i
    constructor
    · intro hi
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr',j,hj,he⟩ := (mem_windowMarks I (chartClock p) (windowCoordinates p.initial p) r).mp hr
      have hh : chartClock p j = chartClock p ((r:ℤ)-p.cuts.length) := by
        rw [chartClock_at_cut p r hr']
        simpa only [windowCoordinates,List.getElem?_eq_getElem hr',Option.getD_some] using he
      exact (hv.injective hh) ▸ hj
    · intro hi
      obtain ⟨r,hr,e,he⟩ := hRe i hi
      refine Finset.mem_image.mpr ⟨r,(mem_windowMarks I (chartClock p) (windowCoordinates p.initial p) r).mpr ⟨hr,i,hi,?_⟩,e.symm⟩
      simpa only [windowCoordinates,List.getElem?_eq_getElem hr,Option.getD_some] using he
  · refine (windowMarks_card_iff hv p hs).mpr fun i hi => ?_
    obtain ⟨r,hr,_,he⟩ := hRe i hi
    exact ⟨r,hr,by simpa only [List.getElem?_eq_getElem hr,Option.getD_some] using he⟩

theorem read_canonical_window {f : Form X D}
    (hf : WindowLocal f) (hRecent : RecentOnOpenCuts f) (hErase : ErasesWindowClock f)
    (p : Timeline X) (hs : p.cuts.Pairwise (fun c d => c.1 < d.1)) (hNeg : ∀ c ∈ p.cuts, c.1 < 0)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) :
    f (chartLabel p) (chartClock p) I = canonicalRead f p I := by
  induction hn : p.cuts.length using Nat.strong_induction_on generalizing p I with
  | h n ih =>
    have hv := chartClock_openCuts p hs hNeg
    by_cases ht : ∀ i ∈ I, -1 < chartClock p i
    · by_cases hAll : ∀ c ∈ p.cuts, -1 < c.1
      · by_cases hCuts : ∀ r (hr : r < p.cuts.length), beforeWindowCut (windowCoordinates p.initial p) r ≠ p.cuts[r].2
        · have hq := reduceWindow_eq_of_changes (-1) 0 p (fun c hc => ⟨hAll c hc,hNeg c hc⟩) hCuts
          have hRec := chartMarks_recover p hs hNeg hI ht
          simp only [canonicalRead,hq,hRec.1,hRec.2,ite_true]
        · push Not at hCuts
          obtain ⟨r,hr,he⟩ := hCuts
          let q := eraseCut p r
          let k : ℤ := (r:ℤ)-p.cuts.length
          have hlen : q.cuts.length+1 = p.cuts.length := eraseCut_length p hr
          have hk : k < 0 := by dsimp [k]; omega
          have hqS : q.cuts.Pairwise (fun c d => c.1 < d.1) := hs.sublist (List.eraseIdx_sublist _ _)
          have hqN : ∀ c ∈ q.cuts, c.1 < 0 := fun c hc => hNeg c ((List.eraseIdx_sublist _ _).subset hc)
          have hLabel : chartLabel p k = chartLabel p (k+1) := by
            change chartLabel p ((r:ℤ)-p.cuts.length) = chartLabel p ((r:ℤ)-p.cuts.length+1)
            rw [chartLabel_before_cut p r hr.le,chartLabel_after_cut p r hr]
            exact he
          have hE := hErase (chartLabel p) (chartClock p) (chartLabel_finiteJumps p) hv k hk hLabel I hI
          have hqR : reduceWindow (-1) 0 q = reduceWindow (-1) 0 p :=
            reduceWindow_erase_redundant (-1) 0 p hr (fun c hc => ⟨hAll c hc,hNeg c hc⟩) he
          by_cases hK : k ∈ I
          · rw [ite_eq_left hK] at hE
            rw [hE,canonicalRead,ite_eq_right]
            intro hCard
            let p' := reduceWindow (-1) 0 p
            obtain ⟨s,hs',he'⟩ := (windowMarks_card_iff hv.strict p' (pairwise_reduceWindowCuts _ _ _ _ hs)).mp hCard k hK
            rw [show chartClock p k = p.cuts[r].1 from chartClock_at_cut p r hr,List.getElem?_eq_getElem hs',Option.getD_some] at he'
            exact redundant_not_visible p hs hr he ⟨s,hs',he'.symm⟩
          · rw [ite_eq_right hK,← chartLabel_eraseCut p hr he,← chartClock_eraseCut p hr hAll] at hE
            have hj : ∀ i ∈ I.image (collapse k), i < 0 := by
              intro i hi
              obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
              rw [collapse_apply]
              split <;> linarith [hI j hj]
            rw [hE,ih q.cuts.length (by omega) q hqS hqN _ hj rfl]
            apply canonicalRead_congr f hqR
            · rw [Finset.image_image]
              apply Finset.image_congr
              intro i hi
              change chartClock q (collapse k i) = chartClock p i
              rw [chartClock_eraseCut p hr hAll]
              exact eraseClock_collapse k _ (fun e => hK (e ▸ hi))
            · exact Finset.card_image_of_injOn (fun i hi j hj e =>
                collapse_injOn k (fun he => hK (he ▸ hi)) (fun he => hK (he ▸ hj)) e)
      · push Not at hAll
        obtain ⟨c,hc,hc'⟩ := hAll
        cases hp : p.cuts with
        | nil => simp [hp] at hc
        | cons a cs =>
          let q : Timeline X := ⟨a.2,cs⟩
          have hp' : p = ⟨p.initial,a::cs⟩ := by cases p; simp_all
          have hhead : a.1 ≤ -1 := by
            rw [hp] at hc hs
            rcases List.mem_cons.mp hc with rfl|hc
            · exact hc'
            · exact ((List.pairwise_cons.mp hs).1 _ hc).le.trans hc'
          have hqS : q.cuts.Pairwise (fun c d => c.1 < d.1) := by rw [hp] at hs; exact (List.pairwise_cons.mp hs).2
          have hqN : ∀ c ∈ q.cuts, c.1 < 0 := fun c hc => hNeg c (hp.symm ▸ List.mem_cons_of_mem _ hc)
          let j : ℤ := -(p.cuts.length:ℤ)
          have hj : j < 0 := by simp [j,hp]; omega
          have hOld : chartClock p j ≤ chartClock p 0-1 := by
            rw [chartClock_zero,show j = ((0:ℕ):ℤ)-p.cuts.length by simp [j],chartClock_at_cut p 0 (by simp [hp])]
            simpa [hp] using hhead
          have hOld' : chartClock q j ≤ chartClock q 0-1 := by
            rw [chartClock_zero,show j = -(cs.length:ℤ)-1 by simp [j,hp]; omega]
            simpa using chart_head_drop_past p.initial a cs
          have hEq (i : ℤ) (hi : j < i) (hi₀ : i ≤ 0) : chartLabel p i = chartLabel q i ∧ chartClock p i = chartClock q i := by
            have hh := chart_head_drop p.initial a cs i (by simpa only [j,hp,List.length_cons] using hi) hi₀
            rwa [← hp'] at hh
          have hJ : ∀ i ∈ I, j < i := by
            intro i hi
            refine hv.strict.lt_iff_lt.mp ?_
            rw [chartClock_zero,zero_sub] at hOld
            exact hOld.trans_lt (ht i hi)
          have hL := hf (chartLabel p) (chartLabel q) (chartClock p) (chartClock q) j
            (chartLabel_finiteJumps p) (chartLabel_finiteJumps q) hv (chartClock_openCuts q hqS hqN)
            hj hOld hOld' (fun i hi hi' => (hEq i hi hi').1) (fun i hi hi' => (hEq i hi hi').2)
          rw [hL,ih cs.length (by rw [← hn,hp,List.length_cons]; omega) q hqS hqN I hI rfl]
          apply canonicalRead_congr f
          · rw [hp']
            simp only [reduceWindow,reduceWindowCuts,ite_eq_left hhead,q]
          · apply Finset.image_congr
            exact fun i hi => (hEq i (hJ i hi) (hI i hi).le).2.symm
          · rfl
    · push Not at ht
      obtain ⟨i,hi,h⟩ := ht
      rw [canonicalRead_badMark f p hs hNeg hi h]
      apply hRecent _ _ _ (chartLabel_finiteJumps p) hv i hi
      simpa only [chartClock_zero,zero_sub] using h

end Bost.Index.Setting

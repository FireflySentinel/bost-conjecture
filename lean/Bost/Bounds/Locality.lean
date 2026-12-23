module

public import Bost.Index.RowAction
public import Bost.LocallyCompact.CosetTerminalSupport
public import Bost.LocallyCompact.CosetTerminalEnergy
public import Bost.LocallyCompact.HaarMarkedColumns
public import Bost.LocallyCompact.HaarPositionDistance
public import Bost.Finite.Near

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.Bounds

open Bost.An Bost.An.Cn Bost.LocallyCompact Bost.LocallyCompact.Timeline

section Cut

variable {X : Type*} [DecidableEq X]

def cutAvg (E : ℝ → ℝ) (u : ℝ) : X → List (ℝ × X) → (X →₀ ℝ)
  | x, [] => Finsupp.single x 1
  | x, (t,y)::cs => (1-E (u-t)) • jump x y + cutAvg E u y cs

omit [DecidableEq X] in
theorem cutAvg_of_zero (E : ℝ → ℝ) (u : ℝ) (x : X) (cs : List (ℝ × X))
    (h : ∀ c ∈ cs, E (u-c.1) = 0) : cutAvg E u x cs = Finsupp.single x 1 := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    rw [cutAvg,h _ List.mem_cons_self,ih y fun d hd => h d (List.mem_cons_of_mem _ hd),jump]
    simp

omit [DecidableEq X] in
theorem cutAvg_append_of_one (E : ℝ → ℝ) (u : ℝ) (x : X) (cs ds : List (ℝ × X))
    (h : ∀ c ∈ cs, E (u-c.1) = 1) :
    cutAvg E u x (cs++ds) = cutAvg E u ((cs.getLast?.map Prod.snd).getD x) ds := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    rw [List.cons_append,cutAvg,h _ List.mem_cons_self,sub_self,zero_smul,zero_add,
      ih y fun d hd => h d (List.mem_cons_of_mem _ hd)]
    cases cs with
    | nil => rfl
    | cons d cs =>
      simp only [List.getLast?_cons_cons]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil d cs)]
      rfl

omit [DecidableEq X] in
theorem cutAvg_map {G : Type*} [Group G] [MulAction G X] (E : ℝ → ℝ) (u T : ℝ) (g : G) (x : X)
    (cs : List (ℝ × X)) :
    cutAvg E u (g • x) (cs.map fun c => (c.1-T,g • c.2)) =
      (cutAvg E (u+T) x cs).mapDomain (g • ·) := by
  induction cs generalizing x with
  | nil => simp [cutAvg]
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    simp only [List.map_cons,cutAvg,ih,Finsupp.mapDomain_add,Finsupp.mapDomain_smul,jump,
      Finsupp.mapDomain_sub,Finsupp.mapDomain_single]
    rw [show u - (t - T) = u + T - t by ring]

theorem cutAvg_reduceWindowCuts (E : ℝ → ℝ) (u a b : ℝ) (x : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) (ha : ∀ c ∈ cs, c.1 ≤ a → E (u-c.1) = 1)
    (hb : ∀ c ∈ cs, b ≤ c.1 → E (u-c.1) = 0) :
    cutAvg E u (reduceWindowCuts a b x cs).initial (reduceWindowCuts a b x cs).cuts =
      cutAvg E u x cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hcs
    have ha' : ∀ c ∈ cs, c.1 ≤ a → E (u-c.1) = 1 := fun d hd => ha d (List.mem_cons_of_mem _ hd)
    have hb' : ∀ c ∈ cs, b ≤ c.1 → E (u-c.1) = 0 := fun d hd => hb d (List.mem_cons_of_mem _ hd)
    by_cases hta : t ≤ a
    · rw [reduceWindowCuts,ite_eq_left hta,ih y hs ha' hb',cutAvg,ha _ List.mem_cons_self hta]
      simp
    by_cases htb : b ≤ t
    · rw [reduceWindowCuts,ite_eq_right hta,ite_eq_left htb]
      change Finsupp.single x 1 = cutAvg E u x ((t,y)::cs)
      rw [cutAvg,hb _ List.mem_cons_self htb,
        cutAvg_of_zero E u y cs fun d hd => hb' d hd (htb.trans (ht d hd))]
      simp [jump]
    by_cases hxy : x = y
    · subst hxy
      rw [reduceWindowCuts,ite_eq_right hta,ite_eq_right htb,ite_eq_left rfl,ih x hs ha' hb',cutAvg,jump]
      simp
    · rw [reduceWindowCuts,ite_eq_right hta,ite_eq_right htb,ite_eq_right hxy]
      change (1-E (u-t)) • jump x y + cutAvg E u y (reduceWindowCuts a b y cs).cuts = _
      have hi := initial_reduceWindowCuts_eq a b y cs fun d hd => (lt_of_not_ge hta).trans_le (ht d hd)
      have hc : cutAvg E u y (reduceWindowCuts a b y cs).cuts = cutAvg E u y cs := by
        have := ih y hs ha' hb'
        rwa [hi] at this
      rw [hc,cutAvg]

omit [DecidableEq X] in
theorem le_of_mem_starts {s : ℝ} {d : Segments X} {c : ℝ × X} (hc : c ∈ starts s d) : s ≤ c.1 := by
  induction d generalizing s with
  | nil => simp [starts] at hc
  | cons z d ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact le_rfl
    · exact (le_add_of_nonneg_right z.1.coe_nonneg).trans (ih hc)

omit [DecidableEq X] in
theorem pairwise_starts (s : ℝ) (d : Segments X) : (starts s d).Pairwise fun c e => c.1 ≤ e.1 := by
  induction d generalizing s with
  | nil => exact List.Pairwise.nil
  | cons c d ih =>
    rw [starts,List.pairwise_cons]
    exact ⟨fun e he => (le_add_of_nonneg_right c.1.coe_nonneg).trans (le_of_mem_starts he),ih (s+c.1)⟩

end Cut

section Path

variable {X : Type*} [DecidableEq X]

def pathCuts (v : ℤ → ℝ) (b : ℤ → X) (j : ℤ) (k : ℕ) : List (ℝ × X) :=
  List.ofFn fun r : Fin k => (v (j+r),b (j+r+1))

omit [DecidableEq X] in
theorem cutAvg_pathCuts (E : ℝ → ℝ) (u : ℝ) (v : ℤ → ℝ) (b : ℤ → X) (j : ℤ) (k : ℕ) :
    cutAvg E u (b j) (pathCuts v b j k) =
      Finsupp.single (b j) 1-∑ r ∈ Finset.range k, E (u-v (j+r)) • jmp b (j+r) := by
  induction k generalizing j with
  | zero => simp [pathCuts,cutAvg]
  | succ k ih =>
    have hl : pathCuts v b j (k+1) = (v j,b (j+1))::pathCuts v b (j+1) k := by
      simp only [pathCuts,List.ofFn_succ,Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,
        Nat.cast_add,Nat.cast_one]
      congr 2
      funext r
      congr 2 <;> ring
    rw [hl,cutAvg,ih (j+1),Finset.sum_range_succ']
    have hs : ∀ r ∈ Finset.range k, E (u-v (j+1+r)) • jmp b (j+1+r) =
        E (u-v (j+(r+1:ℕ))) • jmp b (j+(r+1:ℕ)) := fun r _ => by
      push_cast
      rw [show j+1+(r:ℤ) = j+(r+1) by ring]
    rw [Finset.sum_congr rfl hs]
    simp only [Nat.cast_zero,add_zero,jmp,jump]
    module

omit [DecidableEq X] in
theorem avg_eq_cutAvg {b : ℤ → X} (hb : Tame b) {E : ℝ → ℝ} {v : ℤ → ℝ} {u : ℝ} {j₀ j₁ : ℤ}
    (hj : j₀ < j₁) (h0 : ∀ i ≤ j₀, E (u-v i) = 1) (h1 : ∀ i, j₁ ≤ i → E (u-v i) = 0) :
    avg E v b u = cutAvg E u (b (j₀+1)) (pathCuts v b (j₀+1) (j₁-j₀-1).toNat) := by
  rw [avg_window hb hj h0 h1,cutAvg_pathCuts]
  congr 1
  refine Finset.sum_nbij' (fun i => (i-j₀-1).toNat) (fun r => j₀+1+r) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioo,Finset.mem_range] at hi ⊢
    omega
  · intro r hr
    simp only [Finset.mem_Ioo,Finset.mem_range] at hr ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Ioo] at hi
    omega
  · intro r hr
    omega
  · intro i hi
    simp only [Finset.mem_Ioo] at hi
    rw [show j₀+1+((i-j₀-1).toNat:ℤ) = i by omega]

end Path

section Starts

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem starts_eq_pathCuts (v : ℤ → ℝ) (b : ℤ → X) (j : ℤ) (segs : Segments X)
    (h : ∀ (r : ℕ) (hr : r < List.length segs), v (j+r+1) = v (j+r)+(segs[r]'hr).1 ∧ b (j+r+1) = (segs[r]'hr).2) :
    starts (v j) segs = pathCuts v b j (List.length segs) := by
  induction segs generalizing j with
  | nil => rfl
  | cons c segs ih =>
    have h0 := h 0 (by simp)
    simp only [Nat.cast_zero,add_zero,List.getElem_cons_zero] at h0
    have hl : pathCuts v b j (List.length segs+1) = (v j,b (j+1))::pathCuts v b (j+1) (List.length segs) := by
      simp only [pathCuts,List.ofFn_succ,Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,
        Nat.cast_add,Nat.cast_one]
      congr 2
      funext r
      congr 2 <;> ring
    rw [List.length_cons,hl,starts,← h0.1,ih (j+1) fun r hr => ?_,h0.2]
    have := h (r+1) (by simpa using hr)
    simp only [List.getElem_cons_succ] at this
    push_cast at this
    rw [show j+1+(r:ℤ) = j+(r+1) by ring]
    exact this

end Starts

section Row

open Bost.Index

variable {X : Type*} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X] {o : X}

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem tame_rowLabel (y : RowIndex o) : Tame (rowLabel y) := by
  apply (Set.finite_Ico (-(rowLength y : ℤ)-1) 0).subset
  intro i hi
  simp only [Set.mem_Ico]
  by_contra h
  exact hi (congrArg (rowInitial y) (Fin.ext (show min _ _ = min _ _ by omega)))

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
theorem rowCuts_eq (y : RowIndex o) :
    pathCuts (rowTimes y) (rowLabel y) (-(rowLength y:ℤ)) (rowLength y) =
      List.ofFn fun k : Fin (rowLength y) => y.val.1.val.2.2 k := by
  unfold pathCuts
  congr 1
  funext k
  refine Prod.ext ?_ ?_
  · rw [show -(rowLength y:ℤ)+(k:ℕ) = (k:ℤ)-rowLength y by ring,rowTimes_old]
    rfl
  · rw [show -(rowLength y:ℤ)+(k:ℕ)+1 = ((k.succ:Fin (rowLength y+1)):ℤ)-rowLength y by
      simp only [Fin.val_succ]; push_cast; ring,rowLabel_initial]
    simp [rowInitial]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowTimes_le (y : RowIndex o) {i : ℤ} (hi : i ≤ -(rowLength y:ℤ)-1) : rowTimes y i ≤ -2 := by
  rw [rowTimes,ite_eq_right (by omega),ite_eq_right (by omega)]
  have : (i:ℝ)+(rowLength y:ℝ) ≤ -1 := by exact_mod_cast (by omega : i+(rowLength y:ℤ) ≤ -1)
  linarith

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowTimes_nonneg_eq (y : RowIndex o) {i : ℤ} (hi : 0 ≤ i) : rowTimes y i = 0 := by
  rw [rowTimes,ite_eq_left hi]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
theorem avg_row (y : RowIndex o) {E : ℝ → ℝ} {s : ℝ}
    (h0 : ∀ τ ≤ -2, E (s-τ) = 1) (h1 : E s = 0) :
    avg E (rowTimes y) (rowLabel y) s =
      cutAvg E s y.val.1.val.1 (List.ofFn fun k : Fin (rowLength y) => y.val.1.val.2.2 k) := by
  rw [avg_eq_cutAvg (tame_rowLabel y) (j₀ := -(rowLength y:ℤ)-1) (j₁ := 0) (by omega)
    (fun i hi => h0 _ (rowTimes_le y hi)) (fun i hi => by rw [rowTimes_nonneg_eq y hi,sub_zero]; exact h1)]
  rw [show -(rowLength y:ℤ)-1+1 = -(rowLength y:ℤ) by ring,
    show (0-(-(rowLength y:ℤ)-1)-1).toNat = rowLength y by omega,rowCuts_eq]
  congr 1
  have := rowLabel_initial y 0
  simpa [rowInitial] using this

end Row

section Column

open Bost.LocallyCompact.HaarWords Bost.An.Ops

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [DecidableEq X]

theorem kernelTimes_zero (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) : kernelTimes v t 0 = 0 := by
  simp [kernelTimes,Bost.An.Rows.extendT]

theorem kernelTimes_of_nonpos (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) {i : ℤ} (hi : i ≤ 0) :
    kernelTimes v t i = v i-v 0 := by
  rw [kernelTimes,Bost.An.Rows.extendT,ite_eq_left hi]

theorem kernelTimes_of_gt (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) {i : ℤ} (hi : (m:ℤ) < i) :
    kernelTimes v t i = i+10 := by
  rw [kernelTimes,Bost.An.Rows.extendT,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem kernelTimes_pos (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) (r : Fin m) :
    kernelTimes v t ((r:ℤ)+1) = kernelCutTimes t r := by
  rw [kernelTimes,Bost.An.Rows.extendT,ite_eq_right (by omega),ite_eq_left (by omega)]
  exact Bost.An.Rows.time_pos (kernelCutTimes t) r

theorem kernelTimes_succ (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) (r : Fin m) :
    kernelTimes v t ((r:ℤ)+1) = kernelTimes v t r+t r := by
  rw [kernelTimes_pos]
  rcases r with ⟨q,hq⟩
  cases q with
  | zero =>
    rw [Nat.cast_zero,kernelTimes_zero,zero_add,kernelCutTimes,
      show Finset.Iic (⟨0,hq⟩ : Fin m) = {⟨0,hq⟩} by
        ext k
        simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.le_def,Fin.ext_iff]
        omega,
      Finset.sum_singleton]
  | succ q =>
    have he := kernelTimes_pos v t ⟨q,by omega⟩
    simp only at he
    rw [show (((q+1:ℕ)):ℤ) = (q:ℤ)+1 by push_cast; ring,he,kernelCutTimes,kernelCutTimes,
      show Finset.Iic (⟨q+1,hq⟩ : Fin m) = insert ⟨q+1,hq⟩ (Finset.Iic ⟨q,by omega⟩) by
        ext k
        simp only [Finset.mem_Iic,Finset.mem_insert,Fin.le_def,Fin.ext_iff]
        omega,
      Finset.sum_insert (by simp [Fin.le_def])]
    ring

theorem kernelTimes_last (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) :
    kernelTimes v t m = ∑ j, (t j:ℝ) := by
  have h := kernelTimes_length v t
  simp only [Bost.An.Kernel.len,zero_add,kernelTimes_zero,sub_zero] at h
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem groupValue_endpoint_prod' (u : List (HaarLabel G)) :
    HaarLabel.groupValue (endpoint u) = (u.map HaarLabel.groupValue).prod := by
  induction u with
  | nil => rfl
  | cons u us ih => simp only [endpoint,HaarLabel.groupValue_mul,List.map_cons,List.prod_cons,ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
private theorem wordPrefix_eq_walk' {m : ℕ} (u : Fin (m+1) → HaarLabel G) (i : Fin (m+2)) :
    wordPrefix u i = Bost.An.Rows.walk (fun k => HaarLabel.groupValue (u k)) i.val := by
  have he : (List.ofFn fun j : Fin i.val => u ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩) =
      (List.ofFn u).take i.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,min_eq_left (Nat.le_of_lt_succ i.isLt)]
    · intro j hj hj'
      simp only [List.getElem_ofFn,List.getElem_take]
  rw [wordPrefix,groupEndpoint,he,groupValue_endpoint_prod',Bost.An.Rows.walk,List.map_take,List.map_ofFn]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
omit [DecidableEq X] in
theorem kernelLabels_smul_eq (o : X) (x : History G) {m : ℕ}
    (u : Fin (m+1) → HaarLabel G) (i : Fin m) :
    kernelLabels x u ((i.val:ℤ)+1) • o = addedLabels o u i := by
  have hu : Fin.cons (HaarLabel.groupValue (u 0)) (fun j : Fin m => HaarLabel.groupValue (u j.succ)) =
      fun j => HaarLabel.groupValue (u j) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [kernelLabels,Bost.An.Rows.extendB,ite_eq_right (by omega),hu,addedLabels,wordPrefix_eq_walk']
  congr 2

omit [DecidableEq X] in
theorem segments_length_ofFn {m : ℕ} (t : Fin m → ℝ≥0) (a : Fin m → X) :
    Segments.length (List.ofFn fun j => (t j,a j)) = ∑ j, (t j:ℝ) := by
  simp [Segments.length,List.map_ofFn,Function.comp_def,List.sum_ofFn]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq X] in
theorem tame_kernelLabels_smul (o : X) (x : History G) {m : ℕ} (u : Fin (m+1) → HaarLabel G) :
    Tame fun i => kernelLabels x u i • o :=
  (tame_kernelLabels x u).subset fun _ hi he => hi (congrArg (· • o) he)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem avg_column (o : X) (x : History G) {l : ℕ} (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (hold : Monotone old) (hold0 : ∀ i, old i ≤ 0) (v : ℤ → ℝ) (hv : Monotone v)
    {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ≥0)
    (hT : 1 ≤ ∑ j, (t j:ℝ)) (hT' : ∑ j, (t j:ℝ) ≤ 10)
    {E : ℝ → ℝ} {s : ℝ} (hE1 : ∀ τ ≤ -1, E (s-τ) = 1) (hE0 : ∀ τ, 0 ≤ τ → E (s-τ) = 0) :
    avg E (kernelTimes v t) (fun i => kernelLabels x u i • o) (∑ j, (t j:ℝ)+s) =
      (cutAvg E s (reduceWindow (-1) 0 (normalizedWindow (labelKey o initial u) old t)).initial
        (reduceWindow (-1) 0 (normalizedWindow (labelKey o initial u) old t)).cuts).mapDomain
        (groupEndpoint (m+1) u • ·) := by
  set T := ∑ j, (t j:ℝ) with hTdef
  obtain ⟨m',rfl⟩ : ∃ m', m = m'+1 := by
    cases m with
    | zero => simp [hTdef] at hT; linarith
    | succ m' => exact ⟨m',rfl⟩
  set h := groupEndpoint (m'+1+1) u with hh
  set pn := normalizedWindow (labelKey o initial u) old t with hpn
  let b : ℤ → X := fun i => kernelLabels x u i • o
  let v' : ℤ → ℝ := fun i => kernelTimes v t i-T
  let b' : ℤ → X := fun i => h⁻¹ • b i
  let oldpart : List (ℝ × X) := List.ofFn fun i : Fin l => (old i-T,h⁻¹ • initial i.succ)
  let segs : Segments X := List.ofFn fun j => (t j,h⁻¹ • addedLabels o u j)
  have hcuts0 : pn.cuts = oldpart ++ starts (-T) segs := by
    simp only [hpn,normalizedWindow,labelKey,segments_length_ofFn,oldpart,segs,hh,hTdef]
  have hstarts : starts (-T) segs = pathCuts v' b' 0 (m'+1) := by
    have hs := starts_eq_pathCuts v' b' 0 segs fun r hr => by
      simp only [segs,List.length_ofFn] at hr
      simp only [segs,List.getElem_ofFn,zero_add,v',b',b]
      exact ⟨by rw [kernelTimes_succ v t ⟨r,hr⟩]; ring,by rw [kernelLabels_smul_eq o x u ⟨r,hr⟩]⟩
    simpa only [v',kernelTimes_zero,zero_sub,segs,List.length_ofFn] using hs
  have hsort : pn.cuts.Pairwise fun c d => c.1 ≤ d.1 := by
    rw [hcuts0]
    refine List.pairwise_append.mpr ⟨?_,pairwise_starts _ _,?_⟩
    · exact List.pairwise_ofFn.mpr fun i j hij => by simpa using hold hij.le
    · intro c hc d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      have := le_of_mem_starts hd
      have := hold0 i
      simp only
      linarith
  have hred := cutAvg_reduceWindowCuts E s (-1) 0 pn.initial pn.cuts hsort
    (fun c _ hc => hE1 _ hc) (fun c _ hc => hE0 _ hc)
  have hpc : pathCuts v' b' 0 (m'+1) = (v' 0,b' 1)::pathCuts v' b' 1 m' := by
    simp only [pathCuts,List.ofFn_succ,Fin.val_zero,Nat.cast_zero,zero_add,Fin.val_succ,
      Nat.cast_add,Nat.cast_one]
    congr 2
    funext r
    congr 2 <;> ring
  have hmap : pathCuts v' b' 1 m' = (pathCuts (kernelTimes v t) b 1 m').map
      fun c => (c.1-T,h⁻¹ • c.2) := by
    simp [pathCuts,List.map_ofFn,Function.comp_def,v',b']
  have hone : ∀ c ∈ oldpart ++ [(v' 0,b' 1)], E (s-c.1) = 1 := by
    intro c hc
    apply hE1
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      simp only
      linarith [hold0 i]
    · rw [List.mem_singleton.mp hc]
      simp only [v',kernelTimes_zero]
      linarith
  change _ = (cutAvg E s (reduceWindowCuts (-1) 0 pn.initial pn.cuts).initial
    (reduceWindowCuts (-1) 0 pn.initial pn.cuts).cuts).mapDomain (h • ·)
  rw [hred,hcuts0,hstarts,hpc,← List.singleton_append,← List.append_assoc,
    cutAvg_append_of_one E s _ _ _ hone,List.getLast?_concat]
  simp only [Option.map_some,Option.getD_some]
  rw [hmap,show b' 1 = h⁻¹ • b 1 from rfl,cutAvg_map,← Finsupp.mapDomain_comp]
  have hid : ((h • ·) ∘ (h⁻¹ • ·) : X → X) = id := by
    funext z
    simp
  rw [hid,Finsupp.mapDomain_id,add_comm s T]
  rw [avg_eq_cutAvg (tame_kernelLabels_smul o x u) (j₀ := 0) (j₁ := ((m'+1:ℕ):ℤ)) (by omega)]
  · simp only [zero_add,show ((((m'+1:ℕ):ℤ))-0-1).toNat = m' by omega]
    rfl
  · intro i hi
    rw [show T+s-kernelTimes v t i = s-(kernelTimes v t i-T) by ring]
    apply hE1
    have := kernelTimes_of_nonpos v t hi
    linarith [hv hi]
  · intro i hi
    rw [show T+s-kernelTimes v t i = s-(kernelTimes v t i-T) by ring]
    apply hE0
    rcases hi.eq_or_lt with hi|hi
    · rw [← hi,kernelTimes_last]
      simp [hTdef]
    · rw [kernelTimes_of_gt v t hi]
      have : (0:ℝ) ≤ i := by exact_mod_cast (show (0:ℤ) ≤ i by omega)
      linarith

end Column

section Position

open Bost.Index

variable {G X : Type*} [Group G] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [MulAction G X] [IsIsometricSMul G X]
  {o : X}

def pointPosition (z : X) : ProbabilityPosition X :=
  (⟨fun w => if w = z then 1 else 0,fun w => by dsimp only; split_ifs <;> norm_num,
    (Set.finite_singleton z).subset fun w hw => by
      by_contra h
      exact hw (ite_eq_right h),by
      rw [finsum_eq_single _ z fun w hw => ite_eq_right hw,ite_eq_left rfl]⟩ : EFin X)

def IsPosition (f : X → ℝ) : Prop := (∀ z, 0 ≤ f z) ∧ (Function.support f).Finite ∧ ∑ᶠ z, f z = 1

open scoped Classical in
def positionFun (f : X → ℝ) (d z : X) : ℝ := if IsPosition f then f z else if z = d then 1 else 0

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem isPosition_positionFun (f : X → ℝ) (d : X) : IsPosition (positionFun f d) := by
  by_cases h : IsPosition f
  · have he : positionFun f d = f := funext fun z => by rw [positionFun,ite_eq_left h]
    rw [he]
    exact h
  · have he : positionFun f d = pointPosition d := funext fun z => by rw [positionFun,ite_eq_right h]; rfl
    rw [he]
    exact (show EFin X from pointPosition d).property

def positionOf (f : X → ℝ) (d : X) : ProbabilityPosition X :=
  (⟨positionFun f d,isPosition_positionFun f d⟩ : EFin X)

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [IsIsometricSMul G X] in
theorem isPosition_smul (g : G) (f : X → ℝ) : IsPosition (fun z => f (g⁻¹ • z)) ↔ IsPosition f := by
  have hb : Function.Bijective (fun z : X => g⁻¹ • z) := (MulAction.toPerm (α := G) (β := X) g⁻¹).bijective
  have hsupp : Function.support (fun z => f (g⁻¹ • z)) = (fun z : X => g⁻¹ • z) ⁻¹' Function.support f := rfl
  unfold IsPosition
  rw [finsum_comp (fun z : X => g⁻¹ • z) hb,hsupp]
  refine and_congr ⟨fun h z => by simpa using h (g • z),fun h z => h _⟩ (and_congr ?_ Iff.rfl)
  exact ⟨fun h => by simpa [Set.image_preimage_eq _ hb.2] using h.image (fun z => g⁻¹ • z),
    fun h => h.preimage hb.1.injOn⟩

open scoped Classical in
omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] in
theorem positionOf_apply (f : X → ℝ) (d z : X) :
    positionOf f d z = if IsPosition f then f z else if z = d then 1 else 0 := rfl

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] in
omit [IsIsometricSMul G X] in
theorem positionOf_smul (g : G) (f : X → ℝ) (d : X) :
    positionOf (fun z => f (g⁻¹ • z)) (g • d) = g • positionOf f d := by
  refine ProbabilityPosition.ext fun z => ?_
  rw [ProbabilityPosition.smul_apply,positionOf_apply,positionOf_apply]
  simp only [inv_smul_eq_iff]
  by_cases h : IsPosition f
  · rw [ite_eq_left ((isPosition_smul g f).mpr h),ite_eq_left h]
  · rw [ite_eq_right fun h' => h ((isPosition_smul g f).mp h'),ite_eq_right h]

omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem cosetScoreMaximum_smul (r : ℝ) (g : G) (P : X →₀ ℝ) :
    cosetScoreMaximum r (P.mapDomain (g • ·)) = cosetScoreMaximum r P := by
  unfold cosetScoreMaximum
  congr 1
  ext a
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨g⁻¹ • y,?_⟩
    rw [← centreScore_smul r g P (g⁻¹ • y),smul_inv_smul]
  · rintro ⟨y,rfl⟩
    exact ⟨g • y,centreScore_smul r g P y⟩

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [IsIsometricSMul G X] in
theorem avg_smul_path {b : ℤ → X} (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (g : G) (u : ℝ) :
    avg E v (fun i => g • b i) u = (avg E v b u).mapDomain (g • ·) :=
  (mapDomain_avg (g • ·) hb E v u).symm

def rowScore (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (y : RowIndex o) : ℝ :=
  cosetScoreMaximum r (avg (cdf δ l) (rowTimes y) (rowLabel y) (-1/2))

def rowTerminal (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (y : RowIndex o) (z : X) : ℝ :=
  ∫ t, centreSelect r (avg (cdf δ l) (rowTimes y) (rowLabel y) t) z ∂timeSample ρ (-1/2)

def rowPosition (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (y : RowIndex o) : ProbabilityPosition X :=
  positionOf (fun z => if 0.70 < rowScore r δ l y then rowTerminal r δ l ρ y z else 0) (rowLabel y 0)

omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowPosition_apply {r : ℝ} {δ : ℕ → ℝ} {l : ℕ} {ρ : ℝ} {y : RowIndex o}
    (hq : 0.70 < rowScore r δ l y) (hp : IsPosition (rowTerminal r δ l ρ y)) (z : X) :
    rowPosition r δ l ρ y z = rowTerminal r δ l ρ y z := by
  have he : (fun z => if 0.70 < rowScore r δ l y then rowTerminal r δ l ρ y z else 0) =
      rowTerminal r δ l ρ y := funext fun z => ite_eq_left hq
  rw [rowPosition,he,positionOf_apply,ite_eq_left hp]

omit [IsIsometricSMul G X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem rowLabel_smul_fun (g : G) (y : RowIndex o) : rowLabel (g • y) = fun i => g • rowLabel y i :=
  funext (rowLabel_smul g y)

omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem rowScore_smul (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (g : G) (y : RowIndex o) :
    rowScore r δ l (g • y) = rowScore r δ l y := by
  rw [rowScore,Bost.Index.rowTimes_smul,rowLabel_smul_fun,avg_smul_path (tame_rowLabel y),cosetScoreMaximum_smul,
    rowScore]

omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem rowTerminal_smul (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (g : G) (y : RowIndex o) (z : X) :
    rowTerminal r δ l ρ (g • y) z = rowTerminal r δ l ρ y (g⁻¹ • z) := by
  unfold rowTerminal
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Bost.Index.rowTimes_smul,rowLabel_smul_fun,avg_smul_path (tame_rowLabel y)]
  have := centreSelect_smul r g (avg (cdf δ l) (rowTimes y) (rowLabel y) t) (g⁻¹ • z)
  rwa [smul_inv_smul] at this

omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowPosition_smul (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (g : G) (y : RowIndex o) :
    rowPosition r δ l ρ (g • y) = g • rowPosition r δ l ρ y := by
  unfold rowPosition
  rw [rowScore_smul,show rowTerminal r δ l ρ (g • y) = fun z => rowTerminal r δ l ρ y (g⁻¹ • z) from
    funext (rowTerminal_smul r δ l ρ g y),rowLabel_smul,
    ← positionOf_smul g (fun z => if 0.70 < rowScore r δ l y then rowTerminal r δ l ρ y z else 0)]

end Position

section Discard

open Bost.Index Bost.LocallyCompact.HaarWords Bost.An.Ops Bost.Finite Metric

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [MulAction G X]
  [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}

theorem window_of_dist {E : ℝ → ℝ} {a ρ s : ℝ} (hE : Dist E a) (h : ρ+a < 1/8) (_ : 0 ≤ a)
    (hs : s ∈ Set.Icc (-1/2-ρ) (-1/2+ρ)) :
    (∀ τ ≤ -1, E (s-τ) = 1) ∧ ∀ τ, 0 ≤ τ → E (s-τ) = 0 :=
  ⟨fun τ hτ => hE.one _ (by linarith [hs.1]),fun τ hτ => hE.zero _ (by linarith [hs.2])⟩

omit [DecidableEq X] in
omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem avg_congr_window {E : ℝ → ℝ} {v v' : ℤ → ℝ} {b b' : ℤ → X} (hb : Tame b) (hb' : Tame b')
    {u : ℝ} {j₀ j₁ : ℤ} (hj : j₀ < j₁) (h0 : ∀ i ≤ j₀, E (u-v i) = 1) (h0' : ∀ i ≤ j₀, E (u-v' i) = 1)
    (h1 : ∀ i, j₁ ≤ i → E (u-v i) = 0) (h1' : ∀ i, j₁ ≤ i → E (u-v' i) = 0)
    (hv : ∀ i, j₀ < i → i ≤ j₁ → v i = v' i) (hbb : ∀ i, j₀ < i → i ≤ j₁ → b i = b' i) :
    avg E v b u = avg E v' b' u := by
  rw [avg_eq_cutAvg hb hj h0 h1,avg_eq_cutAvg hb' hj h0' h1',hbb _ (by omega) (by omega)]
  congr 1
  unfold pathCuts
  congr 1
  funext r
  have hr := r.isLt
  rw [hv _ (by omega) (by omega),hbb _ (by omega) (by omega)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem kernelLabels_of_nonpos (x : History G) {m : ℕ} (u : Fin (m+1) → HaarLabel G) {i : ℤ} (hi : i ≤ 0) :
    kernelLabels x u i = x.b i := by
  rw [kernelLabels,Bost.An.Rows.extendB,ite_eq_left hi]

theorem kernelTimes_nonneg (v : ℤ → ℝ) {m : ℕ} (t : Fin m → ℝ≥0) {i : ℤ} (hi : 0 ≤ i) :
    0 ≤ kernelTimes v t i := by
  rcases le_or_gt i m with him|him
  · have := kernelTimes_orderedOn v t le_rfl hi him
    rwa [kernelTimes_zero] at this
  · rw [kernelTimes_of_gt v t him]
    have : (0:ℝ) ≤ i := by exact_mod_cast hi
    linarith

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSingletonClass X] [Countable X] in
omit [DecidableEq X] in
omit [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem avg_kernel_row (σ : X → G) (hσ : ∀ z, σ z • o = z) (y : RowIndex o) {m : ℕ}
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ≥0) {E : ℝ → ℝ} {s : ℝ}
    (hE1 : ∀ τ ≤ -1, E (s-τ) = 1) (hE0 : ∀ τ, 0 ≤ τ → E (s-τ) = 0) :
    (avg E (kernelTimes (rowTimes y) t) (kernelLabels (rowHistory σ y) u) s).mapDomain (· • o) =
      avg E (rowTimes y) (rowLabel y) s := by
  rw [mapDomain_avg (· • o) (tame_kernelLabels _ u)]
  have hkt : ∀ i ≤ 0, kernelTimes (rowTimes y) t i = rowTimes y i := fun i hi => by
    rw [kernelTimes_of_nonpos _ t hi,rowTimes_nonneg_eq y le_rfl,sub_zero]
  refine avg_congr_window (tame_kernelLabels_smul o _ u) (tame_rowLabel y)
    (j₀ := -(rowLength y:ℤ)-1) (j₁ := 0) (by omega) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_) (fun i _ hi => hkt i hi) (fun i _ hi => ?_)
  · rw [hkt i (by omega)]
    exact hE1 _ (by linarith [rowTimes_le y hi])
  · exact hE1 _ (by linarith [rowTimes_le y hi])
  · exact hE0 _ (kernelTimes_nonneg _ t hi)
  · rw [rowTimes_nonneg_eq y hi]
    exact hE0 _ le_rfl
  · show kernelLabels (rowHistory σ y) u i • o = rowLabel y i
    rw [kernelLabels_of_nonpos _ u hi]
    exact rowHistory_label σ hσ y i

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [DecidableEq X] in
omit [BorelSpace X] in
theorem avg_window (y : RowIndex o) (p : Timeline X) (hy : y.val.1.val = windowCoordinates o p)
    {E : ℝ → ℝ} {s : ℝ} (h0 : ∀ τ ≤ -2, E (s-τ) = 1) (h1 : E s = 0) :
    avg E (rowTimes y) (rowLabel y) s = cutAvg E s p.initial p.cuts := by
  rw [avg_row y h0 h1]
  obtain ⟨⟨⟨w,hw⟩,J⟩,hJ⟩ := y
  simp only at hy
  subst hy
  congr 1
  apply List.ext_getElem
  · simp [rowLength,windowCoordinates]
  · intro k hk hk'
    simp [windowCoordinates,List.getElem?_eq_getElem hk']

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem monotone_rowOld (y : RowIndex o) : Monotone (rowOld y) := by
  intro i j hij
  rcases hij.lt_or_eq with h|h
  · exact (y.val.1.property.2.1 i j h j.isLt).le
  · rw [h]

omit [BorelSpace X] [ContinuousSMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem avg_kernel_column (σ : X → G) (y col : RowIndex o) {m : ℕ} (J : Finset ℤ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ≥0)
    (hT : 1 ≤ ∑ j, (t j:ℝ)) (hT' : ∑ j, (t j:ℝ) ≤ 10)
    (hcol : col.val.1.val = (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J u t).1)
    {E : ℝ → ℝ} {s : ℝ} (hE1 : ∀ τ ≤ -1, E (s-τ) = 1) (hE0 : ∀ τ, 0 ≤ τ → E (s-τ) = 0) :
    (avg E (kernelTimes (rowTimes y) t) (kernelLabels (rowHistory σ y) u) (∑ j, (t j:ℝ)+s)).mapDomain (· • o) =
      (avg E (rowTimes col) (rowLabel col) s).mapDomain (groupEndpoint (m+1) u • ·) := by
  rw [mapDomain_avg (· • o) (tame_kernelLabels _ u)]
  change avg E _ (fun i => kernelLabels (rowHistory σ y) u i • o) _ = _
  rw [avg_column o (rowHistory σ y) (rowInitial y) (rowOld y) (monotone_rowOld y) (rowOld_nonpos y)
    (rowTimes y) (rowTimes_monotone y) u t hT hT' hE1 hE0,
    avg_window col _ hcol (fun τ hτ => hE1 τ (by linarith)) (by simpa using hE0 0 le_rfl)]

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [DecidableEq X] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [BorelSpace X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem rowScore_eq (σ : X → G) (hσ : ∀ z, σ z • o = z) (_ : ℝ) (δ : ℕ → ℝ) (l : ℕ) (y : RowIndex o) (s : ℝ) :
    (avg (cdf δ l) (rowTimes y) (rowHistory σ y).b s).mapDomain (· • o) =
      avg (cdf δ l) (rowTimes y) (rowLabel y) s := by
  rw [mapDomain_avg (· • o) (rowHistory σ y).tame]
  congr 1
  funext i
  exact rowHistory_label σ hσ y i

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [BorelSpace X] [ContinuousSMul G X] [IsIsometricSMul G X] in
omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    [DecidableEq X] in
theorem rowTerminal_eq (σ : X → G) (hσ : ∀ z, σ z • o = z) (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ)
    (y : RowIndex o) :
    rowTerminal r δ l ρ y = cosetTerminalVector o r δ l ρ (rowTimes y) (rowHistory σ y).b 0 := by
  funext z
  rw [rowTerminal,cosetTerminalVector,show (0:ℝ)-1/2 = -1/2 by norm_num]
  simp only [rowScore_eq σ hσ r δ l y]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [BorelSpace X] [ContinuousSMul G X] in
omit [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    [DecidableEq X] in
theorem rowTerminal_support {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ z, σ z • o = z)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : (64*Cmu 1)*ρ ≤ 0.01) (y : RowIndex o) (hq : 0.70 < rowScore r δ l y) :
    IsPosition (rowTerminal r δ l ρ y) ∧
      ((Function.support (rowTerminal r δ l ρ y)).ncard:ℝ) ≤ Real.exp (|C₀| * (4*r)) := by
  have hpeak : 0.70 < cosetScoreMaximum r ((avg (cdf δ l) (rowTimes y) (rowHistory σ y).b (0-1/2)).mapDomain (· • o)) := by
    rw [rowScore_eq σ hσ r δ l y,show (0:ℝ)-1/2 = -1/2 by norm_num]
    exact hq
  obtain ⟨h1,h2,-,x,hx,hf,hn⟩ := terminalVector_prob_support (by linarith) (hX.ball_finite (by linarith))
    (hX.ball_finite (by linarith)) o δ hδ hl hρ hsmall (rowTimes y) (rowHistory σ y).tame
    (rowTimes_monotone y) 0 hpeak
  rw [rowTerminal_eq σ hσ r δ l ρ y]
  refine ⟨⟨h1,hf,h2⟩,?_⟩
  exact (Nat.cast_le.mpr hn).trans (hX.ncard_ball_le (by linarith) x)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [BorelSpace X] [ContinuousSMul G X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
theorem rowPosition_support {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ z, σ z • o = z)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : (64*Cmu 1)*ρ ≤ 0.01) (y : RowIndex o) (hq : 0.70 < rowScore r δ l y) :
    (Function.support (rowPosition r δ l ρ y)).ncard ≤ ⌊Real.exp (|C₀| * (4*r))⌋₊ := by
  obtain ⟨hp,hn⟩ := rowTerminal_support hX σ hσ hr δ hδ hl hρ hsmall y hq
  have he : (rowPosition r δ l ρ y : X → ℝ) = rowTerminal r δ l ρ y := by
    funext z
    exact rowPosition_apply hq hp z
  rw [he]
  exact Nat.le_floor hn

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [BorelSpace X] [ContinuousSMul G X] [DiscreteTopology X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
theorem discard_rowBound {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ z, σ z • o = z)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : (64*Cmu 1)*ρ ≤ 0.01)
    (hρl : ρ+∑ j ∈ Finset.range (l+1), δ j < 1/8) {ε : ℝ} (hε : 0 ≤ ε)
    (y col : RowIndex o) {m : ℕ} (J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ≥0)
    (hT : 2 ≤ ∑ j, (t j:ℝ)) (hT' : ∑ j, (t j:ℝ) ≤ 9)
    (hcol : col.val.1.val = (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J u t).1)
    (hD : Discard (rowScore r δ l) (rowPosition r δ l ρ) ε y (groupEndpoint (m+1) u • col)) :
    min (cosetScoreMaximum r ((avg (cdf δ l) (kernelTimes (rowTimes y) t)
        (kernelLabels (rowHistory σ y) u) (-1/2)).mapDomain (· • o)))
      (cosetScoreMaximum r ((avg (cdf δ l) (kernelTimes (rowTimes y) t)
        (kernelLabels (rowHistory σ y) u) ((∑ j, (t j:ℝ))-1/2)).mapDomain (· • o))) ≤ 0.72 ∨
    (1/2*ε)^2 < ∑ᶠ z, (cosetTerminalVector o r δ l ρ (kernelTimes (rowTimes y) t)
        (kernelLabels (rowHistory σ y) u) (∑ j, (t j:ℝ)) z -
      cosetTerminalVector o r δ l ρ (kernelTimes (rowTimes y) t) (kernelLabels (rowHistory σ y) u) 0 z)^2 := by
  set T := ∑ j, (t j:ℝ) with hTdef
  set h := groupEndpoint (m+1) u with hh
  have hE := cdf_dist' hδ l
  have ha : 0 ≤ ∑ j ∈ Finset.range (l+1), δ j := Finset.sum_nonneg fun j _ => (hδ j).le
  have hwin : ∀ s ∈ Set.Icc (-1/2-ρ) (-1/2+ρ), (∀ τ ≤ -1, cdf δ l (s-τ) = 1) ∧
      ∀ τ, 0 ≤ τ → cdf δ l (s-τ) = 0 := fun s hs => window_of_dist hE hρl ha hs
  have hmid : (-1/2:ℝ) ∈ Set.Icc (-1/2-ρ) (-1/2+ρ) := ⟨by linarith,by linarith⟩
  have hq1 : cosetScoreMaximum r ((avg (cdf δ l) (kernelTimes (rowTimes y) t)
      (kernelLabels (rowHistory σ y) u) (-1/2)).mapDomain (· • o)) = rowScore r δ l y := by
    rw [avg_kernel_row σ hσ y u t (hwin _ hmid).1 (hwin _ hmid).2,rowScore]
  have hq2 : cosetScoreMaximum r ((avg (cdf δ l) (kernelTimes (rowTimes y) t)
      (kernelLabels (rowHistory σ y) u) (T-1/2)).mapDomain (· • o)) = rowScore r δ l (h • col) := by
    rw [show T-1/2 = T+(-1/2) by ring,avg_kernel_column σ y col J u t (by linarith) (by linarith) hcol
      (hwin _ hmid).1 (hwin _ hmid).2,cosetScoreMaximum_smul,rowScore_smul,rowScore]
  have hπ0 : cosetTerminalVector o r δ l ρ (kernelTimes (rowTimes y) t) (kernelLabels (rowHistory σ y) u) 0 =
      rowTerminal r δ l ρ y := by
    funext z
    rw [cosetTerminalVector,rowTerminal,show (0:ℝ)-1/2 = -1/2 by norm_num]
    refine integral_congr_ae ((ae_timeSample_mem_Icc hρ (-1/2)).mono fun s hs => ?_)
    simp only
    rw [avg_kernel_row σ hσ y u t (hwin s hs).1 (hwin s hs).2]
  have hπT : cosetTerminalVector o r δ l ρ (kernelTimes (rowTimes y) t) (kernelLabels (rowHistory σ y) u) T =
      rowTerminal r δ l ρ (h • col) := by
    funext z
    rw [cosetTerminalVector,show T-1/2 = T+(-1/2) by ring,← translated_timeSample_integral hρ,
      rowTerminal_smul,rowTerminal]
    refine integral_congr_ae ((ae_timeSample_mem_Icc hρ (-1/2)).mono fun s hs => ?_)
    simp only
    rw [avg_kernel_column σ y col J u t (by linarith) (by linarith) hcol (hwin s hs).1 (hwin s hs).2,
      ← centreSelect_smul r h _ (h⁻¹ • z),smul_inv_smul]
  rw [hq1,hq2,hπ0,hπT]
  rcases le_or_gt (min (rowScore r δ l y) (rowScore r δ l (h • col))) 0.72 with hm|hm
  · exact Or.inl hm
  right
  rcases hD with hD|hD
  · exact absurd hD (not_le.mpr hm)
  have hy := (rowTerminal_support hX σ hσ hr δ hδ hl hρ hsmall y
    (by linarith [min_le_left (rowScore r δ l y) (rowScore r δ l (h • col))])).1
  have hc := (rowTerminal_support hX σ hσ hr δ hδ hl hρ hsmall (h • col)
    (by linarith [min_le_right (rowScore r δ l y) (rowScore r δ l (h • col))])).1
  rw [Real.lt_sqrt (by linarith)] at hD
  unfold ProbabilityPosition.squaredDistance at hD
  simp only [rowPosition_apply (by linarith [min_le_left (rowScore r δ l y) (rowScore r δ l (h • col))]) hy,
    rowPosition_apply (by linarith [min_le_right (rowScore r δ l y) (rowScore r δ l (h • col))]) hc] at hD
  calc (1/2*ε)^2 = (ε/2)^2 := by ring
    _ < _ := hD
    _ = _ := finsum_congr fun z => by ring

end Discard

section Model

open Bost.Index Bost.An.Ops Metric

variable {X : Type*} [MetricSpace X] [DecidableEq X]

def modelCuts {k : ℕ} (a : Fin k → X) (c : Fin k → ℝ) : List (ℝ × X) := List.ofFn fun i => (c i,a i)

omit [MetricSpace X] [DecidableEq X] in
theorem modelCuts_succ {k : ℕ} (a : Fin (k+1) → X) (c : Fin (k+1) → ℝ) :
    modelCuts a c = (c 0,a 0)::modelCuts (fun i => a i.succ) (fun i => c i.succ) :=
  List.ofFn_succ

omit [MetricSpace X] [DecidableEq X] in
theorem pairwise_modelCuts {k : ℕ} (a : Fin k → X) {c : Fin k → ℝ} (hc : Monotone c) :
    (modelCuts a c).Pairwise fun p q => p.1 ≤ q.1 :=
  List.pairwise_ofFn.mpr fun i j hij => by simpa using hc hij.le

def modelScore (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (x₀ : X) {k : ℕ} (a : Fin k → X) (c : Fin k → ℝ) : ℝ :=
  cosetScoreMaximum r (cutAvg (cdf δ l) (-1/2) x₀ (modelCuts a c))

def modelTerminal (r : ℝ) (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (x₀ : X) {k : ℕ} (a : Fin k → X)
    (c : Fin k → ℝ) (z : X) : ℝ :=
  ∫ t, centreSelect r (cutAvg (cdf δ l) t x₀ (modelCuts a c)) z ∂timeSample ρ (-1/2)

omit [MetricSpace X] [DecidableEq X] in
theorem cutAvg_eq_zero (E : ℝ → ℝ) (u : ℝ) {z : X} :
    ∀ (x : X) (cs : List (ℝ × X)), z ≠ x → (∀ c ∈ cs, c.2 ≠ z) → cutAvg E u x cs z = 0
  | x,[],hx,_ => by simp [cutAvg,Ne.symm hx]
  | x,(t,y)::cs,hx,hcs => by
    have hy : y ≠ z := hcs (t,y) List.mem_cons_self
    rw [cutAvg,Finsupp.add_apply,cutAvg_eq_zero E u y cs (Ne.symm hy) fun c hc => hcs c (List.mem_cons_of_mem _ hc)]
    simp [jump,Ne.symm hx,hy]

omit [MetricSpace X] in
theorem modelCuts_support (E : ℝ → ℝ) (u : ℝ) (x₀ : X) {k : ℕ} (a : Fin k → X) (c : Fin k → ℝ) :
    ∀ z ∉ insert x₀ (Finset.univ.image a), cutAvg E u x₀ (modelCuts a c) z = 0 := by
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists] at hz
  refine cutAvg_eq_zero E u x₀ _ hz.1 fun p hp => ?_
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact hz.2 i

omit [MetricSpace X] [DecidableEq X] in
theorem cutAvg_total (E : ℝ → ℝ) (u : ℝ) :
    ∀ (x : X) (cs : List (ℝ × X)), (cutAvg E u x cs).sum (fun _ c => c) = 1 := by
  have key : ∀ P : X →₀ ℝ, P.sum (fun _ c => c) = Finsupp.linearCombination ℝ (fun _ => (1:ℝ)) P :=
    fun P => by simp [Finsupp.linearCombination_apply]
  intro x cs
  induction cs generalizing x with
  | nil => rw [key,cutAvg,Finsupp.linearCombination_single,smul_eq_mul,mul_one]
  | cons c cs ih =>
    rw [cutAvg,key,map_add,map_smul,jump,map_sub,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,← key,ih]
    simp

omit [MetricSpace X] in
theorem cutAvg_nonneg_aux {E : ℝ → ℝ} (hE : Monotone E) (u : ℝ) (z : X) :
    ∀ (x : X) (cs : List (ℝ × X)) (lam : ℝ), 0 ≤ lam → cs.Pairwise (fun p q => p.1 ≤ q.1) →
      (∀ c ∈ cs, 0 ≤ E (u-c.1) ∧ E (u-c.1) ≤ lam) →
      0 ≤ lam*Finsupp.single x (1:ℝ) z+(cutAvg E u x cs z-Finsupp.single x (1:ℝ) z)
  | x,[],lam,hl,_,_ => by
    simp only [cutAvg,sub_self,add_zero]
    exact mul_nonneg hl (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
  | x,(t,y)::cs,lam,hl,hs,hb => by
    obtain ⟨he0,he1⟩ := hb (t,y) List.mem_cons_self
    have hs' := List.pairwise_cons.mp hs
    have ih := cutAvg_nonneg_aux hE u z y cs (E (u-t)) he0 hs'.2 fun c hc =>
      ⟨(hb c (List.mem_cons_of_mem _ hc)).1,hE (by linarith [hs'.1 c hc])⟩
    rw [cutAvg,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,jump,Finsupp.sub_apply]
    have hx : 0 ≤ Finsupp.single x (1:ℝ) z := by rw [Finsupp.single_apply]; split_ifs <;> norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) hx]

omit [MetricSpace X] in
theorem isProb_cutAvg {E : ℝ → ℝ} {a : ℝ} (hE : Dist E a) (u : ℝ) (x : X) (cs : List (ℝ × X))
    (hs : cs.Pairwise fun p q => p.1 ≤ q.1) : IsProb (cutAvg E u x cs) := by
  refine ⟨fun z => ?_,cutAvg_total E u x cs⟩
  have h := cutAvg_nonneg_aux hE.mono u z x cs 1 zero_le_one hs fun c _ => ⟨hE.nonneg _,hE.le_one _⟩
  simpa using h

omit [MetricSpace X] in
theorem cutAvg_eq_sum (U : Finset X) (P : X →₀ ℝ) (hP : ∀ z ∉ U, P z = 0) :
    P = ∑ i : U, Finsupp.single i.val (P i.val) := by
  ext w
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hw : w ∈ U
  · rw [Finset.sum_eq_single ⟨w,hw⟩ (fun j _ hj => ite_eq_right fun h => hj (Subtype.ext h))
      (fun h => absurd (Finset.mem_univ _) h),ite_eq_left rfl]
  · rw [hP w hw]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    exact ite_eq_right (fun h : j.val = w => hw (h ▸ j.property))

omit [MetricSpace X] [DecidableEq X] in
theorem continuous_cutAvg_apply {E : ℝ → ℝ} (hE : Continuous E) (z : X) {k : ℕ} (x₀ : X)
    (a : Fin k → X) : Continuous fun p : (Fin k → ℝ) × ℝ => cutAvg E p.2 x₀ (modelCuts a p.1) z := by
  induction k generalizing x₀ with
  | zero =>
    simp only [modelCuts,List.ofFn_zero,cutAvg]
    exact continuous_const
  | succ k ih =>
    simp only [modelCuts_succ,cutAvg,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub (hE.comp (continuous_snd.sub ((continuous_apply 0).comp
      continuous_fst)))).mul continuous_const).add ((ih (x₀ := a 0) (a := fun i => a i.succ)).comp
      ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd))

theorem continuous_modelSelect {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    {E : ℝ → ℝ} (hE : Continuous E) (x₀ : X) {k : ℕ} (a : Fin k → X) (z : X) :
    Continuous fun p : (Fin k → ℝ) × ℝ => centreSelect r (cutAvg E p.2 x₀ (modelCuts a p.1)) z := by
  set U := insert x₀ (Finset.univ.image a)
  have he : (fun p : (Fin k → ℝ) × ℝ => centreSelect r (cutAvg E p.2 x₀ (modelCuts a p.1)) z) =
      (fun u : U → ℝ => centreSelect r (∑ i : U, Finsupp.single i.val (u i)) z) ∘
        (fun p i => cutAvg E p.2 x₀ (modelCuts a p.1) i.val) := by
    funext p
    rw [Function.comp_apply,← cutAvg_eq_sum U _ (modelCuts_support E p.2 x₀ a p.1)]
  rw [he]
  exact (centreSelect_smooth hr U z h₂).continuous.comp
    (continuous_pi fun i => continuous_cutAvg_apply hE i.val x₀ a)

theorem exists_modelChart {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite) (E : ℝ → ℝ)
    (x₀ : X) {k : ℕ} (a : Fin k → X) :
    ∃ T : Finset X, ∀ (c : Fin k → ℝ) (u : ℝ), ∀ y ∉ T, centreScore r (cutAvg E u x₀ (modelCuts a c)) y = 0 := by
  obtain ⟨T,hT⟩ := centreScore_finite_support hr (insert x₀ (Finset.univ.image a)) h₂
  exact ⟨T,fun c u => hT _ fun w hw => by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hw) (modelCuts_support E u x₀ a c w h)⟩

theorem centreSelect_le_one_of {r : ℝ} {T : Finset X} {P : X →₀ ℝ}
    (hT : ∀ y ∉ T, centreSelect r P y = 0) (z : X) : centreSelect r P z ≤ 1 := by
  by_cases hz : z ∈ T
  · exact (Finset.single_le_sum (f := centreSelect r P) (fun j _ => centreSelect_nonneg ..) hz).trans (by
      rw [← finsum_eq_sum_of_support_subset _ (fun j hj => by by_contra h; exact hj (hT j h))]
      exact centreSelect_sum_le r P)
  · rw [hT z hz]
    exact zero_le_one

theorem exists_modelTerminal_support {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (δ : ℕ → ℝ) (l : ℕ) (ρ : ℝ) (x₀ : X) {k : ℕ} (a : Fin k → X) :
    ∃ T : Finset X, ∀ (c : Fin k → ℝ), ∀ z ∉ T, modelTerminal r δ l ρ x₀ a c z = 0 := by
  obtain ⟨T,hT⟩ := exists_modelChart hr h₂ (cdf δ l) x₀ a
  exact ⟨T,fun c z hz => integral_eq_zero_of_ae (ae_of_all _ fun t =>
    centreSelect_zero (by rw [hT c t z hz]; norm_num))⟩

private theorem continuous_integral_bounded {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (F : Y × ℝ → ℝ) (hF : Continuous F)
    (hbound : ∀ p, 0 ≤ F p ∧ F p ≤ 1) :
    Continuous (fun y => ∫ t, F (y,t) ∂μ) := by
  refine MeasureTheory.continuous_of_dominated (μ := μ) (F := fun y t => F (y,t))
    (bound := fun _ => (1:ℝ)) (fun y => (hF.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable)
    (fun y => ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hbound _).1]; exact (hbound _).2)
    (integrable_const _) (ae_of_all _ fun t => hF.comp (continuous_id'.prodMk continuous_const))

theorem continuous_modelTerminal {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (l : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : X) {k : ℕ} (a : Fin k → X)
    (z : X) : Continuous fun c => modelTerminal r δ l ρ x₀ a c z := by
  let : Fact (0 < ρ) := ⟨hρ⟩
  obtain ⟨T,hT⟩ := exists_modelChart hr h₂ (cdf δ l) x₀ a
  have hc := continuous_modelSelect hr h₂ (cdf_smooth hδ l).continuous x₀ a z
  let μ : Measure ℝ := timeSample ρ (-1/2)
  let : IsProbabilityMeasure μ := timeSample_probability (-1/2)
  let F (p : (Fin k → ℝ) × ℝ) := centreSelect r (cutAvg (cdf δ l) p.2 x₀ (modelCuts a p.1)) z
  have hf : Continuous F := hc
  have hbound (p : (Fin k → ℝ) × ℝ) : 0 ≤ F p ∧ F p ≤ 1 := by
    refine ⟨centreSelect_nonneg .., ?_⟩
    exact centreSelect_le_one_of (fun y hy => centreSelect_zero (by rw [hT p.1 p.2 y hy]; norm_num)) z
  change Continuous (fun c : Fin k → ℝ => ∫ t, F (c,t) ∂μ)
  exact continuous_integral_bounded μ F hf hbound

theorem continuousOn_modelScore {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (l : ℕ) (x₀ : X) {k : ℕ} (a : Fin k → X) :
    ContinuousOn (modelScore r δ l x₀ a) {c | Monotone c} := by
  set U := insert x₀ (Finset.univ.image a)
  obtain ⟨T,hT⟩ := centreScore_finite_support hr U h₂
  have hn : (insert x₀ T).Nonempty := ⟨x₀,Finset.mem_insert_self ..⟩
  let P := fun c => cutAvg (cdf δ l) (-1/2) x₀ (modelCuts a c)
  have hPU : ∀ c, (P c).support ⊆ U := fun c w hw => by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hw) (modelCuts_support _ _ x₀ a c w h)
  have hcont : Continuous fun c => (insert x₀ T).sup' hn (centreScore r (P c)) := by
    refine Continuous.finset_sup'_apply hn fun y _ => ?_
    have he : (fun c => centreScore r (P c) y) = fun c => ∑ w ∈ U, P c w*centreWindow r w y :=
      funext fun c => Finsupp.sum_of_support_subset _ (hPU c) _ (fun w _ => zero_mul _)
    rw [he]
    exact continuous_finsetSum _ fun w _ => ((continuous_cutAvg_apply (cdf_smooth hδ l).continuous w x₀ a).comp
      (continuous_id.prodMk continuous_const)).mul continuous_const
  refine hcont.continuousOn.congr fun c hc => ?_
  exact (cosetScoreMaximum_on_chart r (P c) (isProb_cutAvg (cdf_dist' hδ l) _ x₀ _ (pairwise_modelCuts a hc))
    (insert x₀ T) hn fun y hy => hT (P c) (hPU c) y fun h => hy (Finset.mem_insert_of_mem h)).1

end Model

end Bost.Bounds

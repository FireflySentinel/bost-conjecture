module

public import Bost.LocallyCompact.CosetJointPartition

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def reduceWindowCuts (a b : ℝ) (x : X) : List (ℝ × X) → Timeline X
  | [] => ⟨x,[]⟩
  | (s,y)::cs =>
    if s ≤ a then reduceWindowCuts a b y cs
    else if b ≤ s then ⟨x,[]⟩
    else if x = y then reduceWindowCuts a b x cs
    else ⟨x,(s,y)::(reduceWindowCuts a b y cs).cuts⟩

def reduceWindow (a b : ℝ) (p : Timeline X) : Timeline X :=
  reduceWindowCuts a b p.initial p.cuts

private theorem reduceWindowCuts_append_before (a b : ℝ) (x : X) (pre post : List (ℝ × X))
    (hpre : ∀ c ∈ pre, c.1 ≤ a) :
    reduceWindowCuts a b x (pre++post) =
      reduceWindowCuts a b (pre.foldl (fun _ c => c.2) x) post := by
  induction pre generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    simp only [List.cons_append,reduceWindowCuts,ite_eq_left (hpre _ List.mem_cons_self),List.foldl_cons]
    exact ih y (fun k hk => hpre k (List.mem_cons_of_mem _ hk))

theorem reduceWindow_extendAt_independent (a b s : ℝ) (p q : Timeline X)
    (hp : ∀ c ∈ p.cuts, c.1 ≤ a) (hq : ∀ c ∈ q.cuts, c.1 ≤ a)
    (hs : s ≤ a) (w : ℝ≥0 × X) (ws : Segments X) :
    reduceWindow a b (p.extendAt s (w::ws)) = reduceWindow a b (q.extendAt s (w::ws)) := by
  unfold reduceWindow extendAt
  rw [reduceWindowCuts_append_before _ _ _ _ _ hp,reduceWindowCuts_append_before _ _ _ _ _ hq]
  simp only [starts,reduceWindowCuts,ite_eq_left hs]

theorem reduceWindow_normalize_long {G : Type*} [Group G] [MulAction G X] (g : G)
    (p q : Timeline X) (hp : ∀ c ∈ p.cuts, c.1 ≤ 0) (hq : ∀ c ∈ q.cuts, c.1 ≤ 0)
    (w : ℝ≥0 × X) (ws : Segments X) (hT : 1 ≤ Segments.length (w::ws)) :
    let T := Segments.length (w::ws)
    reduceWindow (-1) 0 (normalize g T (p.extendAt 0 (w::ws))) =
      reduceWindow (-1) 0 (normalize g T (q.extendAt 0 (w::ws))) := by
  dsimp only
  let T := Segments.length (w::ws)
  have hpre (v : Timeline X) (hv : ∀ c ∈ v.cuts, c.1 ≤ 0) :
      ∀ c ∈ (normalize g T v).cuts, c.1 ≤ -1 := by
    intro c hc
    change c ∈ ((v.cuts.map (fun c => (c.1 + -T,c.2))).map (fun c => (c.1,g⁻¹ • c.2))) at hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have := hv k hk
    dsimp only
    linarith
  rw [normalize_extendAt,normalize_extendAt]
  exact reduceWindow_extendAt_independent (-1) 0 (0-T) _ _ (hpre p hp) (hpre q hq)
    (by linarith) (w.1,g⁻¹ • w.2) (ws.act g⁻¹)

theorem cuts_reduceWindowCuts_sublist (a b : ℝ) (x : X) (cs : List (ℝ × X)) :
    (reduceWindowCuts a b x cs).cuts.Sublist cs := by
  induction cs generalizing x with
  | nil => simp [reduceWindowCuts]
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    unfold reduceWindowCuts
    split_ifs
    · exact (ih y).cons _
    · exact List.nil_sublist _
    · exact (ih x).cons _
    · exact (ih y).cons_cons _

theorem initial_reduceWindowCuts_eq (a b : ℝ) (x : X) (cs : List (ℝ × X))
    (h : ∀ c ∈ cs, a < c.1) : (reduceWindowCuts a b x cs).initial = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    have hs : a < s := h _ List.mem_cons_self
    simp only [reduceWindowCuts,ite_eq_right hs.not_ge]
    split_ifs
    · rfl
    · exact ih x (fun c hc => h c (List.mem_cons_of_mem _ hc))
    · rfl

omit [DecidableEq X] in
private theorem foldl_before_cuts (x : X) (cs : List (ℝ × X)) {t : ℝ}
    (ht : ∀ c ∈ cs, t < c.1) :
    cs.foldl (fun y c => if c.1 ≤ t then c.2 else y) x = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons,ite_eq_right (ht c List.mem_cons_self).not_ge]
    exact ih x (fun k hk => ht k (List.mem_cons_of_mem _ hk))

theorem sample_reduceWindowCuts (a b : ℝ) (x : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) {t : ℝ} (hat : a ≤ t) (htb : t < b) :
    (reduceWindowCuts a b x cs).sample t = (⟨x,cs⟩ : Timeline X).sample t := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    have hs (d : ℝ × X) (hd : d ∈ cs) : s ≤ d.1 := (List.pairwise_cons.mp hcs).1 d hd
    have htail := (List.pairwise_cons.mp hcs).2
    by_cases hl : s ≤ a
    · rw [reduceWindowCuts,ite_eq_left hl,ih y htail]
      simp [sample,hl.trans hat]
    · by_cases hr : b ≤ s
      · rw [reduceWindowCuts,ite_eq_right hl,ite_eq_left hr]
        change x = (cs.foldl (fun z c => if c.1 ≤ t then c.2 else z) (if s ≤ t then y else x))
        simp only [ite_eq_right (htb.trans_le hr).not_ge]
        exact (foldl_before_cuts x cs (fun d hd => htb.trans_le (hr.trans (hs d hd)))).symm
      · by_cases he : x = y
        · rw [reduceWindowCuts,ite_eq_right hl,ite_eq_right hr,ite_eq_left he,ih x htail]
          simp [sample,he]
        · rw [reduceWindowCuts,ite_eq_right hl,ite_eq_right hr,ite_eq_right he]
          by_cases ht : s ≤ t
          · have hinit := initial_reduceWindowCuts_eq a b y cs
              (fun d hd => (lt_of_not_ge hl).trans_le (hs d hd))
            simpa only [sample,List.foldl_cons,ite_eq_left ht,hinit] using ih y htail
          · have ht' : ∀ d ∈ cs, t < d.1 := fun d hd => (lt_of_not_ge ht).trans_le (hs d hd)
            simp only [sample,List.foldl_cons,ite_eq_right ht]
            rw [foldl_before_cuts x cs ht',foldl_before_cuts x _ (fun d hd =>
              ht' d ((cuts_reduceWindowCuts_sublist a b y cs).subset hd))]

theorem cut_mem_Ioo_of_reduceWindowCuts (a b : ℝ) (x : X) (cs : List (ℝ × X))
    {c : ℝ × X} (hc : c ∈ (reduceWindowCuts a b x cs).cuts) : c.1 ∈ Ioo a b := by
  induction cs generalizing x with
  | nil => simp [reduceWindowCuts] at hc
  | cons d cs ih =>
    rcases d with ⟨s,y⟩
    unfold reduceWindowCuts at hc
    split_ifs at hc with hl hr he
    · exact ih y hc
    · simp at hc
    · exact ih x hc
    · rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨lt_of_not_ge hl,lt_of_not_ge hr⟩
      · exact ih y hc

def ChangesLabel (x : X) : List (ℝ × X) → Prop
  | [] => True
  | c::cs => x ≠ c.2 ∧ ChangesLabel c.2 cs

theorem changesLabel_reduceWindowCuts (a b : ℝ) (x : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) :
    ChangesLabel (reduceWindowCuts a b x cs).initial (reduceWindowCuts a b x cs).cuts := by
  induction cs generalizing x with
  | nil => trivial
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp hcs
    unfold reduceWindowCuts
    split_ifs with hl hr he
    · exact ih y ht
    · trivial
    · exact ih x ht
    · have hi := initial_reduceWindowCuts_eq a b y cs
        (fun d hd => (lt_of_not_ge hl).trans_le (hs d hd))
      refine ⟨he,?_⟩
      have hh := ih y ht
      rw [hi] at hh
      exact hh

theorem pairwise_reduceWindowCuts (a b : ℝ) (x : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 < d.1) :
    (reduceWindowCuts a b x cs).cuts.Pairwise fun c d => c.1 < d.1 :=
  hcs.sublist (cuts_reduceWindowCuts_sublist a b x cs)

abbrev WindowCoordinates (X : Type*) := X × ℕ × (ℕ → ℝ × X)

def windowCoordinates (o : X) (p : Timeline X) : WindowCoordinates X :=
  ⟨p.initial,p.cuts.length,fun i => p.cuts[i]?.getD (0,o)⟩

omit [DecidableEq X] in
theorem windowCoordinates_injective (o : X) : Function.Injective (windowCoordinates o) := by
  intro p q h
  have hinit := congrArg Prod.fst h
  have hlen := congrArg (fun x : WindowCoordinates X => x.2.1) h
  have hc := congrArg (fun x : WindowCoordinates X => x.2.2) h
  have hcuts : p.cuts = q.cuts := by
    refine List.ext_getElem hlen fun i hp hq => ?_
    simpa only [windowCoordinates,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.getD_some]
      using congrFun hc i
  cases p
  cases q
  congr

private def coordCons (x : X) (c : ℝ × X) (p : WindowCoordinates X) : WindowCoordinates X :=
  ⟨x,p.2.1+1,fun i => Nat.casesOn i c fun j => p.2.2 j⟩

omit [DecidableEq X] in
private theorem coordinates_cons (o x y : X) (c : ℝ × X) (cs : List (ℝ × X)) :
    windowCoordinates o (⟨x,c::cs⟩ : Timeline X) = coordCons x c (windowCoordinates o ⟨y,cs⟩) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  cases j <;> rfl

variable {Z : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [MeasurableSpace Z]

omit [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
private theorem measurable_coordCons {x : Z → X} {c : Z → ℝ × X} {p : Z → WindowCoordinates X}
    (hx : Measurable x) (hc : Measurable c) (hp : Measurable p) :
    Measurable (fun z => coordCons (x z) (c z) (p z)) := by
  refine hx.prodMk ((hp.snd.fst.add_const 1).prodMk (Measurable.of_eval ?_))
  intro i
  cases i with
  | zero => exact hc
  | succ i => exact (measurable_pi_apply i).comp hp.snd.snd

theorem measurable_windowCoordinates_reduceWindowCuts (o : X) (a b : ℝ) {ι : Type*}
    (f : ι → Z → ℝ × X) (hf : ∀ i, Measurable (f i)) (is : List ι) {x : Z → X}
    (hx : Measurable x) :
    Measurable (fun z => windowCoordinates o (reduceWindowCuts a b (x z) (is.map (fun i => f i z)))) := by
  classical
  induction is generalizing x with
  | nil =>
    have he : (fun z => windowCoordinates o (reduceWindowCuts a b (x z) (List.map (fun i => f i z) []))) =
        fun z => ((x z,0,fun _ : ℕ => (0,o)) : WindowCoordinates X) := by
      funext z
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      cases i <;> rfl
    rw [he]
    exact hx.prodMk measurable_const
  | cons i is ih =>
    have hnil : Measurable (fun z => windowCoordinates o (⟨x z,[]⟩ : Timeline X)) := by
      have he : (fun z => windowCoordinates o (⟨x z,[]⟩ : Timeline X)) =
          fun z => ((x z,0,fun _ : ℕ => (0,o)) : WindowCoordinates X) := by
        funext z
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext j
        cases j <;> rfl
      rw [he]
      exact hx.prodMk measurable_const
    have hright : Measurable (fun z => coordCons (x z) (f i z)
        (windowCoordinates o (reduceWindowCuts a b ((f i z).2) (is.map (fun j => f j z))))) :=
      measurable_coordCons hx (hf i) (ih (hf i).snd)
    have hleft := ih (hf i).snd
    have hsame := ih hx
    have h : Measurable (fun z =>
        if (f i z).1 ≤ a then windowCoordinates o (reduceWindowCuts a b ((f i z).2) (is.map (fun j => f j z)))
        else if b ≤ (f i z).1 then windowCoordinates o (⟨x z,[]⟩ : Timeline X)
        else if x z = (f i z).2 then windowCoordinates o (reduceWindowCuts a b (x z) (is.map (fun j => f j z)))
        else coordCons (x z) (f i z)
          (windowCoordinates o (reduceWindowCuts a b ((f i z).2) (is.map (fun j => f j z))))) :=
      Measurable.ite (measurableSet_le (hf i).fst measurable_const) hleft
        (Measurable.ite (measurableSet_le measurable_const (hf i).fst) hnil
          (Measurable.ite (measurableSet_eq_fun hx (hf i).snd) hsame hright))
    convert h using 1
    funext z
    rcases he : f i z with ⟨s,y⟩
    simp only [List.map_cons,he,reduceWindowCuts,apply_ite (windowCoordinates o)]
    split_ifs <;> try rfl
    let q := reduceWindowCuts a b y (is.map (fun j => f j z))
    exact coordinates_cons o (x z) q.initial (s,y) q.cuts

end Bost.LocallyCompact.Timeline

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq X]
  [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [MulAction G X] [ContinuousSMul G X] {m l : ℕ}

private def startFunctions {Z : Type*} [MeasurableSpace Z] (s : Z → ℝ) (hs : Measurable s) :
    List ({d : Z → NNReal // Measurable d} × X) → List {f : Z → ℝ × X // Measurable f}
  | [] => []
  | (d,x)::r => ⟨fun z => (s z,x),hs.prodMk measurable_const⟩ ::
      startFunctions (fun z => s z + d.1 z) (hs.add (measurable_coe_nnreal_real.comp d.2)) r

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X] [Countable X] in
private theorem eval_startFunctions {Z : Type*} [MeasurableSpace Z]
    (s : Z → ℝ) (hs : Measurable s) (r : List ({d : Z → NNReal // Measurable d} × X)) (z : Z) :
    (startFunctions s hs r).map (fun f => f.1 z) =
      Timeline.starts (s z) (r.map fun (d,x) => (d.1 z,x)) := by
  induction r generalizing s with
  | nil => rfl
  | cons d r ih =>
    rcases d with ⟨d,x⟩
    simp only [startFunctions,List.map_cons,Timeline.starts,ih]

private theorem measurable_normalizedWindowCoordinates (o : X) (key : LabelKey X m l) (old : Fin l → ℝ) :
    Measurable (fun d => Timeline.windowCoordinates o
      (Timeline.reduceWindow (-1) 0 (normalizedWindow key old d))) := by
  let T : (Fin m → NNReal) → ℝ := fun d => (List.ofFn fun j => (d j : ℝ)).sum
  have hT : Measurable T := by
    simp only [T,List.sum_ofFn]
    exact Finset.measurable_sum _ fun i _ => measurable_coe_nnreal_real.comp (measurable_pi_apply i)
  let hs : Measurable (fun d => -(T d)) := hT.neg
  let f : Fin l → {f : (Fin m → NNReal) → ℝ × X // Measurable f} := fun i =>
    ⟨fun d => (old i-T d,key.2.1 i.succ),(measurable_const.sub hT).prodMk measurable_const⟩
  let g : Fin m → {d : (Fin m → NNReal) → NNReal // Measurable d} × X := fun i =>
    (⟨fun d => d i,measurable_pi_apply i⟩,key.2.2 i)
  let is := List.ofFn f ++ startFunctions (fun d => -(T d)) hs (List.ofFn g)
  have h := Timeline.measurable_windowCoordinates_reduceWindowCuts o (-1) 0
    Subtype.val Subtype.property is (measurable_const (a := key.2.1 0))
  convert h using 1
  funext d
  have hT₀ : T d = Timeline.Segments.length (List.ofFn fun j => (d j,key.1 j)) := by
    simp only [Timeline.Segments.length,List.map_ofFn,Function.comp_def,T]
  simp only [is,List.map_append,eval_startFunctions,List.map_ofFn,Function.comp_def,f,g,hT₀]
  rfl

theorem measurable_reducedNormalizedWindow (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ) :
    Measurable (fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
      Timeline.windowCoordinates o (Timeline.reduceWindow (-1) 0
        (normalizedWindow (labelKey o initial z.1) old z.2))) :=
  measurable_cosetChartRead o initial _ (fun k => measurable_normalizedWindowCoordinates o k old)

end Bost.LocallyCompact

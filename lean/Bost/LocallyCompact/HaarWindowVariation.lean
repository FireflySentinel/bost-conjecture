module

public import Bost.LocallyCompact.CosetReducedWindow
public import Bost.LocallyCompact.HaarZeroDuration
public import Bost.LocallyCompact.HaarMarkedColumns

@[expose] public section

noncomputable section
open Set
open scoped NNReal

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

namespace Timeline

def windowVariation (o : X) (p : Timeline X) : ℝ :=
  variationBetween p.initial o (p.cuts.map Prod.snd)

theorem dist_le_windowVariation (o : X) (p : Timeline X) (x : X)
    (hx : x = p.initial ∨ x ∈ p.cuts.map Prod.snd) : dist x o ≤ windowVariation o p := by
  obtain ⟨z,cs⟩ := p
  induction cs generalizing z with
  | nil =>
    have he : x = z := hx.resolve_right (by simp)
    subst x
    rfl
  | cons c cs ih =>
    change x=z ∨ x ∈ c.2::cs.map Prod.snd at hx
    have htail : windowVariation o (⟨c.2,cs⟩ : Timeline X) ≤ windowVariation o ⟨z,c::cs⟩ := by
      change variationBetween c.2 o (cs.map Prod.snd) ≤ dist z c.2+variationBetween c.2 o (cs.map Prod.snd)
      linarith [dist_nonneg (x := z) (y := c.2)]
    rcases hx with rfl|hx
    · exact variationBetween_sublist x o (List.nil_sublist _)
    · exact (ih c.2 (List.mem_cons.mp hx)).trans htail

variable [DecidableEq X]

theorem windowVariation_reduceWindowCuts_le (a b : ℝ) (o z : X) (cs : List (ℝ × X))
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) :
    windowVariation o (reduceWindowCuts a b z cs) ≤ windowVariation o ⟨z,cs⟩ := by
  induction cs generalizing z with
  | nil => exact le_rfl
  | cons c cs ih =>
    rcases c with ⟨s,y⟩
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp hcs
    unfold reduceWindowCuts
    split_ifs with hl hr he
    · exact (ih y ht).trans (by
        change variationBetween y o (cs.map Prod.snd) ≤ dist z y+variationBetween y o (cs.map Prod.snd)
        linarith [dist_nonneg (x := z) (y := y)])
    · exact dist_le_windowVariation o ⟨z,(s,y)::cs⟩ z (Or.inl rfl)
    · subst y
      change windowVariation o (reduceWindowCuts a b z cs) ≤ dist z z+windowVariation o ⟨z,cs⟩
      simpa only [dist_self,zero_add] using ih z ht
    · have hi := initial_reduceWindowCuts_eq a b y cs
        (fun d hd => (lt_of_not_ge hl).trans_le (hs d hd))
      change dist z y+variationBetween y o ((reduceWindowCuts a b y cs).cuts.map Prod.snd) ≤
        dist z y+windowVariation o ⟨y,cs⟩
      exact add_le_add_right (by simpa only [windowVariation,hi] using ih y ht) _

omit [PseudoMetricSpace X] [DecidableEq X] in
private theorem starts_ge (s : ℝ) (v : Segments X) {c : ℝ × X} (hc : c ∈ starts s v) : s ≤ c.1 := by
  induction v generalizing s with
  | nil => simp [starts] at hc
  | cons z v ih =>
    unfold starts at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact le_rfl
    · exact (le_add_of_nonneg_right z.1.coe_nonneg).trans (ih _ hc)

omit [PseudoMetricSpace X] [DecidableEq X] in
private theorem pairwise_starts (s : ℝ) (v : Segments X) :
    (starts s v).Pairwise fun c d => c.1 ≤ d.1 := by
  induction v generalizing s with
  | nil => exact List.Pairwise.nil
  | cons z v ih =>
    rw [starts,List.pairwise_cons]
    exact ⟨fun d hd => (le_add_of_nonneg_right z.1.coe_nonneg).trans (starts_ge _ _ hd),ih _⟩

omit [PseudoMetricSpace X] [DecidableEq X] in
@[simp] theorem starts_label_list (s : ℝ) (v : Segments X) :
    (starts s v).map Prod.snd = v.map Prod.snd := by
  induction v generalizing s with
  | nil => rfl
  | cons c cs ih => simp [starts,ih]

omit [DecidableEq X] in
theorem label_mem_closedBall_of_windowVariation_le (o : X) (p : Timeline X) {r : ℝ}
    (hp : windowVariation o p ≤ r) (x : X) (hx : x = p.initial ∨ x ∈ p.cuts.map Prod.snd) :
    x ∈ Metric.closedBall o r := dist_le_windowVariation o p x hx |>.trans hp

def coordinateVariation (o : X) (w : WindowCoordinates X) : ℝ :=
  variationBetween w.1 o (List.ofFn fun i : Fin w.2.1 => (w.2.2 i.val).2)

omit [DecidableEq X] in
theorem coordinateVariation_windowCoordinates (o : X) (p : Timeline X) :
    coordinateVariation o (windowCoordinates o p) = windowVariation o p := by
  have he : (List.ofFn fun i : Fin p.cuts.length =>
      ((p.cuts[i.val]?).getD (0,o)).2) = p.cuts.map Prod.snd := by
    apply List.ext_getElem
    · simp
    · intro i hi hp
      have h : i < p.cuts.length := by simpa only [List.length_map] using hp
      simp only [List.getElem_ofFn,List.getElem?_eq_getElem h,Option.getD_some,List.getElem_map]
  unfold coordinateVariation windowVariation
  exact congrArg (variationBetween p.initial o) he

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [DecidableEq X] in
theorem measurable_coordinateVariation (o : X) : Measurable (coordinateVariation o) := by
  let F (n : ℕ) (w : WindowCoordinates X) := variationBetween w.1 o (List.ofFn fun i : Fin n => (w.2.2 i.val).2)
  have hF (n : ℕ) : Measurable (F n) := by
    let L := fun w : WindowCoordinates X => (w.1,fun i : Fin n => (w.2.2 i.val).2)
    have hL : Measurable L := measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd)).snd)
    have hV : Measurable (fun z : X × (Fin n → X) => variationBetween z.1 o (List.ofFn z.2)) :=
      measurable_of_countable _
    exact hV.comp hL
  intro E hE
  have he : coordinateVariation o ⁻¹' E = ⋃ n : ℕ, {w : WindowCoordinates X | w.2.1 = n} ∩ F n ⁻¹' E := by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    refine ⟨fun h => ⟨w.2.1,rfl,h⟩,fun ⟨n,hn,h⟩ => ?_⟩
    change F w.2.1 w ∈ E
    rwa [hn]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun measurable_snd.fst measurable_const).inter (hF n hE)

end Timeline

namespace HaarWords

open Timeline

variable [DecidableEq X]

omit [PseudoMetricSpace X] [IsIsometricSMul G X] [DecidableEq X] in
private theorem prefixLabels_eq_walkLabels (o : X) (g : G) (w : List (HaarLabel G)) :
    prefixLabels o g w = walkLabels o g (w.map HaarLabel.groupValue) := by
  induction w generalizing g with
  | nil => rfl
  | cons u v ih => simp only [prefixLabels,walkLabels,List.map_cons,ih]

private theorem groupValue_endpoint_list (w : List (HaarLabel G)) :
    HaarLabel.groupValue (endpoint w) = (w.map HaarLabel.groupValue).prod := by
  induction w with
  | nil => simp [endpoint]
  | cons u w ih => simp only [endpoint,HaarLabel.groupValue_mul,List.map_cons,List.prod_cons,ih]

omit [PseudoMetricSpace X] [DecidableEq X] in
private theorem labels_zip_sublist (u : List ℝ≥0) (w : List X) : ((u.zip w).map Prod.snd).Sublist w := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih =>
    cases w with
    | nil => simp
    | cons b w => exact (ih w).cons_cons b

omit [PseudoMetricSpace X] [IsIsometricSMul G X] in
private theorem reduced_normalizedWord_eq_empty (o : X) (p : Timeline X) (w : List (HaarLabel G))
    (d : List ℝ≥0) (hp : ∀ c ∈ p.cuts, c.1 ≤ 0)
    (hT : 1 ≤ Segments.length (d.zip (prefixLabels o 1 w))) :
    reduceWindow (-1) 0 (normalizedWordTimeline o p w d) =
      reduceWindow (-1) 0 (normalizedWordTimeline o ⟨o,[]⟩ w d) := by
  let v : Segments X := d.zip (prefixLabels o 1 w)
  let h := HaarLabel.groupValue (endpoint w)
  have hv : v ≠ [] := by
    intro he
    have hh : (1:ℝ) ≤ Segments.length v := hT
    rw [he] at hh
    norm_num [Segments.length] at hh
  change reduceWindow (-1) 0 (normalize h (Segments.length v) (p.extendAt 0 v)) =
    reduceWindow (-1) 0 (normalize h (Segments.length v) ((⟨o,[]⟩ : Timeline X).extendAt 0 v))
  cases he : v with
  | nil => exact (hv he).elim
  | cons z zs => exact reduceWindow_normalize_long h p ⟨o,[]⟩ hp (by simp) z zs (he ▸ hT)

omit [PseudoMetricSpace X] [IsIsometricSMul G X] in
theorem length_cuts_normalizedWord_le (o : X) (p : Timeline X) (w : List (HaarLabel G))
    (d : List ℝ≥0) (hp : ∀ c ∈ p.cuts, c.1 ≤ 0)
    (hT : 1 ≤ Segments.length (d.zip (prefixLabels o 1 w))) :
    (reduceWindow (-1) 0 (normalizedWordTimeline o p w d)).cuts.length ≤ d.length := by
  rw [reduced_normalizedWord_eq_empty o p w d hp hT]
  let v : Segments X := d.zip (prefixLabels o 1 w)
  let h := HaarLabel.groupValue (endpoint w)
  change (reduceWindow (-1) 0 (normalize h (Segments.length v) ((⟨o,[]⟩ : Timeline X).extendAt 0 v))).cuts.length ≤ _
  rw [normalize_extendAt,zero_sub]
  change (reduceWindowCuts (-1) 0 (h⁻¹ • o) (starts (-(Segments.length v)) (v.act h⁻¹))).cuts.length ≤ _
  refine (cuts_reduceWindowCuts_sublist _ _ _ _).length_le.trans ?_
  have hlen (s : ℝ) (a : Segments X) : (starts s a).length = List.length a := by
    induction a generalizing s with
    | nil => rfl
    | cons c cs ih => simp [starts,ih]
  rw [hlen]
  simp only [Segments.act,List.length_map,v,List.length_zip,min_le_left]

theorem windowVariation_normalizedWord_le (o : X) (p : Timeline X) (w : List (HaarLabel G))
    (d : List ℝ≥0) (hp : ∀ c ∈ p.cuts, c.1 ≤ 0)
    (hT : 1 ≤ Segments.length (d.zip (prefixLabels o 1 w))) :
    windowVariation o (reduceWindow (-1) 0 (normalizedWordTimeline o p w d)) ≤
      (w.map fun g => displacement o (HaarLabel.groupValue g)).sum := by
  let q : Timeline X := ⟨o,[]⟩
  let v : Segments X := d.zip (prefixLabels o 1 w)
  let h := HaarLabel.groupValue (endpoint w)
  let T := Segments.length v
  have htail : (v.map Prod.snd).Sublist (walkLabels o 1 (w.map HaarLabel.groupValue)) := by
    rw [← prefixLabels_eq_walkLabels]
    exact labels_zip_sublist d _
  rw [reduced_normalizedWord_eq_empty o p w d hp hT]
  change windowVariation o (reduceWindow (-1) 0 (normalize h T (q.extendAt 0 v))) ≤ _
  rw [normalize_extendAt,zero_sub]
  change windowVariation o (reduceWindowCuts (-1) 0 (h⁻¹ • o) (starts (-T) (v.act h⁻¹))) ≤ _
  refine (windowVariation_reduceWindowCuts_le _ _ _ _ _ (pairwise_starts _ _)).trans ?_
  have hb : h⁻¹ • ((1*(w.map HaarLabel.groupValue).prod) • o) = o := by
    rw [one_mul,← groupValue_endpoint_list]
    exact inv_smul_smul h o
  have hlabels : ((v.act h⁻¹).map Prod.snd) = (v.map Prod.snd).map (h⁻¹ • ·) := by
    simp only [Segments.act,List.map_map,Function.comp_def]
  simp only [windowVariation,starts_label_list,hlabels]
  simpa only [one_smul,hb,List.map_map,Function.comp_def] using
    variationBetween_translated_subwalk o 1 h⁻¹ (w.map HaarLabel.groupValue) htail

omit [PseudoMetricSpace X] [IsIsometricSMul G X] [DecidableEq X] in
private theorem getElem_prefixLabels (o : X) (g : G) (w : List (HaarLabel G)) {i : ℕ}
    (hi : i < w.length) :
    (prefixLabels o g w)[i]'(by simpa using hi) = (g*HaarLabel.groupValue (endpoint (w.take (i+1)))) • o := by
  induction w generalizing g i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp [prefixLabels,endpoint]
    | succ i =>
      simp only [prefixLabels,List.getElem_cons_succ,List.take_succ_cons,endpoint,HaarLabel.groupValue_mul]
      rw [← mul_assoc]
      exact ih _ (by simpa using hi)

omit [Group G] in
private theorem ofFn_wordPrefix_take {n : ℕ} (u : Fin n → HaarLabel G) (i : Fin (n+1)) :
    List.ofFn (fun j : Fin i.val => u ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩) =
      (List.ofFn u).take i.val := by
  apply List.ext_getElem
  · simp [min_eq_left (Nat.le_of_lt_succ i.isLt)]
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getElem_take]

omit [PseudoMetricSpace X] [IsIsometricSMul G X] [DecidableEq X] in
private theorem zip_wordPrefix {m : ℕ} (o : X) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    (List.ofFn t).zip (prefixLabels o 1 (List.ofFn u)) = List.ofFn fun i => (t i,addedLabels o u i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have him : i < m := by simpa only [List.length_ofFn] using hj
    have hiu : i < (List.ofFn u).length := by simp; omega
    simp only [List.getElem_zip,List.getElem_ofFn]
    rw [getElem_prefixLabels o 1 _ hiu,one_mul]
    congr 1
    simp only [addedLabels,wordPrefix,groupEndpoint]
    exact congrArg (fun w => HaarLabel.groupValue (endpoint w) • o)
      (ofFn_wordPrefix_take u ⟨i+1,by omega⟩).symm

theorem normalizedWindow_geometry [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G X]
    {m l : ℕ} (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (hOld : ∀ i, old i ≤ 0)
    (hT : 1 ≤ (∑ i, (t i:ℝ))) :
    let y := reduceWindow (-1) 0 (normalizedWindow (labelKey o initial u) old t)
    y.cuts.length ≤ m ∧ windowVariation o y ≤ totalLength (displacement o) (m+1) u := by
  dsimp only
  let p : Timeline X := ⟨initial 0,List.ofFn fun i => (old i,initial i.succ)⟩
  let w := List.ofFn u
  let d := List.ofFn t
  have hp : ∀ c ∈ p.cuts, c.1 ≤ 0 := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact hOld i
  have hlen : 1 ≤ Segments.length (d.zip (prefixLabels o 1 w)) := by
    dsimp only [d,w]
    rw [zip_wordPrefix]
    simpa only [Segments.length,List.map_ofFn,Function.comp_def,List.sum_ofFn] using hT
  have he : normalizedWordTimeline o p w d = normalizedWindow (labelKey o initial u) old t := by
    dsimp only [normalizedWordTimeline,d,w]
    rw [zip_wordPrefix]
    exact normalize_word_eq_window o initial u old t
  rw [← he]
  refine ⟨(length_cuts_normalizedWord_le o p w d hp hlen).trans_eq List.length_ofFn,?_⟩
  simpa only [totalLength,w,List.map_ofFn,Function.comp_def,List.sum_ofFn] using
    windowVariation_normalizedWord_le o p w d hp hlen

theorem markedNormalizedWindow_retained [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X] [Countable X] [ContinuousSMul G X]
    {m l N : ℕ} {L : ℝ} (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ) (v : ℤ → ℝ)
    (J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (hOld : ∀ i, old i ≤ 0)
    (hT : 1 ≤ (∑ i, (t i:ℝ))) (hdeg : m ≤ N) (hlen : totalLength (displacement o) (m+1) u ≤ L) :
    let y := (markedNormalizedWindow o initial old v J u t).1
    y.2.1 ≤ N ∧ coordinateVariation o y ≤ L := by
  dsimp only [markedNormalizedWindow]
  rw [coordinateVariation_windowCoordinates]
  have h := normalizedWindow_geometry o initial old u t hOld hT
  exact ⟨h.1.trans hdeg,h.2.trans hlen⟩

omit [IsIsometricSMul G X] in
theorem markedNormalizedWindow_eq_of_long [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X] [Countable X] [ContinuousSMul G X]
    {m l l' : ℕ} (o : X) (initial : Fin (l+1) → X) (initial' : Fin (l'+1) → X)
    (old : Fin l → ℝ) (old' : Fin l' → ℝ) (v v' : ℤ → ℝ)
    (J : Finset ℤ) (hJ : ∀ i ∈ J, 0 < i)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hOld : ∀ i, old i ≤ 0) (hOld' : ∀ i, old' i ≤ 0) (hT : 1 ≤ (∑ i, (t i:ℝ))) :
    markedNormalizedWindow o initial old v J u t = markedNormalizedWindow o initial' old' v' J u t := by
  let w := List.ofFn u
  let d := List.ofFn t
  have hlen : 1 ≤ Segments.length (d.zip (prefixLabels o 1 w)) := by
    dsimp only [d,w]
    rw [zip_wordPrefix]
    simpa only [Segments.length,List.map_ofFn,Function.comp_def,List.sum_ofFn] using hT
  have hpath {n : ℕ} (a : Fin (n+1) → X) (s : Fin n → ℝ) (hs : ∀ i, s i ≤ 0) :
      reduceWindow (-1) 0 (normalizedWindow (labelKey o a u) s t) =
        reduceWindow (-1) 0 (normalizedWordTimeline o ⟨o,[]⟩ w d) := by
    let p : Timeline X := ⟨a 0,List.ofFn fun i => (s i,a i.succ)⟩
    have hp : ∀ c ∈ p.cuts, c.1 ≤ 0 := by
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact hs i
    have he : normalizedWordTimeline o p w d = normalizedWindow (labelKey o a u) s t := by
      dsimp only [normalizedWordTimeline,d,w]
      rw [zip_wordPrefix]
      exact normalize_word_eq_window o a u s t
    rw [← he]
    exact reduced_normalizedWord_eq_empty o p w d hp hlen
  have ht (i : ℤ) (hi : i ∈ J) : kernelTimes v t i = kernelTimes v' t i := by
    simp only [kernelTimes,Bost.An.Rows.extendT,ite_eq_right (not_le.mpr (hJ i hi))]
  dsimp only [markedNormalizedWindow]
  rw [hpath initial old hOld,hpath initial' old' hOld']
  congr 1
  ext j
  simp only [mem_windowMarks]
  exact and_congr_right fun _ => ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,by rwa [← ht i hi]⟩,
    fun ⟨i,hi,h⟩ => ⟨i,hi,by rwa [ht i hi]⟩⟩

end HaarWords

end Bost.LocallyCompact

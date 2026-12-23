module

public import Bost.LocallyCompact.HaarNested
public import Bost.LocallyCompact.HaarOrderedFubini

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.LocallyCompact.HaarWords

namespace Bost.LocallyCompact.HaarTransition

variable {G X A : Type*} [MeasurableSpace G] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [CompleteSpace A] (T : HaarTransition (HaarLabel G) X A)

def wordDensity : (m : ℕ) → X → (X → A) → ((Fin m → HaarLabel G) × (Fin m → ℝ)) → A
  | 0,x,F,_ => F x
  | m+1,x,F,z =>
    let y := T.next x (z.1 0) (z.2 0+T.time x)
    T.weight x (z.1 0) (wordDensity m y F (Fin.tail z.1,fun i => z.2 i.succ-z.2 0))

def wordTimeMeasure (m : ℕ) (x : X) (B : ℝ) :
    Measure ((Fin m → HaarLabel G) × (Fin m → ℝ)) :=
  (wordMeasure T.measure m).prod (volume.restrict (orderedTimeSimplex m (B-T.time x)))

private theorem Reach.time_le (ht : ∀ x g t, T.time x < t → T.time (T.next x g t) = t)
    {m : ℕ} {x y : X} (h : T.Reach m x y) : T.time x ≤ T.time y := by
  induction m generalizing x with
  | zero =>
    change x = y at h
    subst y
    exact le_rfl
  | succ m ih =>
    obtain ⟨g,t,ht',hr⟩ := h
    have hnext : T.time (T.next x g t) = t := ht x g t ht'
    exact ht'.le.trans (hnext.symm ▸ ih hr)

private theorem Iter.zero_of_late (ht : ∀ x g t, T.time x < t → T.time (T.next x g t) = t)
    {B : ℝ} {F : X → A} (hF : ∀ x, B ≤ T.time x → F x = 0)
    {m : ℕ} {x : X} (hB : B ≤ T.time x) {a : A} (h : T.Iter m x F a) : a = 0 :=
  (h.congr (fun y hy => hF y (hB.trans (hy.time_le T ht)))).unique (Iter.zero T m x)

private theorem ray_eq_bounded (g : ℝ → A) (a b : ℝ) (hz : ∀ s, a < s → b ≤ s → g s = 0) :
    (∫ s in Ioi a, g s) = ∫ s in Ioo a b, g s := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases h : a < s
  · by_cases hb : s < b
    · rw [indicator_of_mem h,indicator_of_mem ⟨h,hb⟩]
    · rw [indicator_of_mem h,indicator_of_notMem (fun hs => hb hs.2),hz s h (le_of_not_gt hb)]
  rw [indicator_of_notMem h,indicator_of_notMem (fun hs => h hs.1)]

private theorem shiftedInterval (a B : ℝ) :
    (MeasurableEquiv.addRight a) ⁻¹' Ioo a B = Ioo 0 (B-a) := by
  ext s
  change (a < s+a ∧ s+a < B) ↔ (0 < s ∧ s < B-a)
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩

theorem Iter.integral_ordered [SigmaFinite T.measure]
    (ht : ∀ x g t, T.time x < t → T.time (T.next x g t) = t)
    {B : ℝ} {F : X → A} (hF : ∀ x, B ≤ T.time x → F x = 0)
    (hInt : ∀ m x, T.time x < B → Integrable (T.wordDensity m x F) (T.wordTimeMeasure m x B))
    {m : ℕ} {x : X} {a : A} (hx : T.time x < B) (h : T.Iter m x F a) :
    a = ∫ z, T.wordDensity m x F z ∂T.wordTimeMeasure m x B := by
  induction m generalizing x a with
  | zero =>
    have hE : orderedTimeSimplex 0 (B-T.time x) = univ := by
      ext z
      exact iff_true_intro ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    change F x = a at h
    rw [← h]
    simp only [wordDensity,MeasureTheory.integral_const,wordTimeMeasure,hE,Measure.restrict_univ]
    have hmass : ((wordMeasure T.measure 0).prod (volume : Measure (Fin 0 → ℝ))).real univ = 1 := by
      rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,wordMeasure,Measure.pi_univ,
        volume_pi,Measure.pi_univ]
      simp
    rw [hmass,one_smul]
  | succ m ih =>
    obtain ⟨q,hq,hs⟩ := h
    rw [← hq.2.2,wordTimeMeasure,integral_orderedHaar_cons T.measure m (B-T.time x)
      (T.wordDensity (m+1) x F) (hInt (m+1) x hx)]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    change T.weight x g (∫ t in Ioi (T.time x), q g t) =
      ∫ s in Icc 0 (B-T.time x), ∫ w in univ ×ˢ orderedTimeSimplex m (B-T.time x-s),
        T.wordDensity (m+1) x F (Fin.cons g w.1,Fin.cons s (fun j => s+w.2 j))
        ∂(wordMeasure T.measure m).prod volume
    have hz (t : ℝ) (hlt : T.time x < t) (hB : B ≤ t) : q g t = 0 :=
      (hs g t hlt).zero_of_late T ht hF ((ht x g t hlt).symm ▸ hB)
    have hm : MeasurePreserving (MeasurableEquiv.addRight (T.time x)) volume volume :=
      measurePreserving_add_right volume (T.time x)
    rw [ray_eq_bounded _ _ _ hz,← hm.setIntegral_preimage_emb
      (MeasurableEquiv.addRight (T.time x)).measurableEmbedding,shiftedInterval,integral_Icc_eq_integral_Ioo]
    have hq' : IntegrableOn (q g ∘ MeasurableEquiv.addRight (T.time x)) (Ioo 0 (B-T.time x)) :=
      by
        rw [← shiftedInterval]
        exact (hm.integrableOn_comp_preimage (MeasurableEquiv.addRight _).measurableEmbedding).mpr
          ((hq.1 g).mono_set Ioo_subset_Ioi_self)
    rw [← (T.weight x g).integral_comp_comm hq']
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hS
    let y := T.next x g (s+T.time x)
    have hpos : T.time x < s+T.time x := by linarith [hS.1]
    have hy : T.time y = s+T.time x := ht x g (s+T.time x) hpos
    have hyB : T.time y < B := by rw [hy]; linarith [hS.2]
    have he : q g (s+T.time x) = ∫ w, T.wordDensity m y F w ∂T.wordTimeMeasure m y B :=
      ih hyB (hs g (s+T.time x) hpos)
    have hprod : (wordMeasure T.measure m).prod (volume.restrict (orderedTimeSimplex m (B-T.time x-s))) =
        ((wordMeasure T.measure m).prod volume).restrict (univ ×ˢ orderedTimeSimplex m (B-T.time x-s)) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := wordMeasure T.measure m) (ν := volume) univ (orderedTimeSimplex m (B-T.time x-s)))
    rw [show (q g ∘ MeasurableEquiv.addRight (T.time x)) s = q g (s+T.time x) from rfl,he]
    rw [(T.weight x g).integral_comp_comm (hInt m y hyB),wordTimeMeasure,hy,
      show B-(s+T.time x) = B-T.time x-s by ring,hprod]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod (isCompact_orderedTimeSimplex _ _).measurableSet) ?_
    intro w _
    rw [wordDensity]
    simp only [Fin.cons_zero,Fin.tail_cons,Fin.cons_succ,add_sub_cancel_left,y]

theorem Iter.integral_ordered_comp [SigmaFinite T.measure]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ht : ∀ x g t, T.time x < t → T.time (T.next x g t) = t)
    {B : ℝ} {F : X → A} (hF : ∀ x, B ≤ T.time x → F x = 0)
    {m : ℕ} {x : X} {a : A} (L : A →L[ℝ] V)
    (hInt : Integrable (fun z => L (T.wordDensity m x F z)) (T.wordTimeMeasure m x B))
    (hx : T.time x < B) (h : T.Iter m x F a) :
    L a = ∫ z, L (T.wordDensity m x F z) ∂T.wordTimeMeasure m x B := by
  induction m generalizing L x a with
  | zero =>
    have hE : orderedTimeSimplex 0 (B-T.time x) = univ := by
      ext z
      exact iff_true_intro ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    change F x = a at h
    rw [← h]
    simp only [wordDensity,MeasureTheory.integral_const,wordTimeMeasure,hE,Measure.restrict_univ]
    have hmass : ((wordMeasure T.measure 0).prod (volume : Measure (Fin 0 → ℝ))).real univ = 1 := by
      rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,wordMeasure,Measure.pi_univ,
        volume_pi,Measure.pi_univ]
      simp
    rw [hmass,one_smul]
  | succ m ih =>
    obtain ⟨q,hq,hs⟩ := h
    obtain ⟨hSlices,hEq⟩ := orderedHaar_cons T.measure m (B-T.time x) (fun z => L (T.wordDensity (m+1) x F z)) hInt
    rw [← hq.2.2,← L.integral_comp_comm hq.2.1,wordTimeMeasure,hEq]
    refine integral_congr_ae (hSlices.mono fun g hg => ?_)
    let Lg := L.comp (T.weight x g)
    change Lg (∫ t in Ioi (T.time x), q g t) =
      ∫ s in Icc 0 (B-T.time x), ∫ w in univ ×ˢ orderedTimeSimplex m (B-T.time x-s),
        L (T.wordDensity (m+1) x F (Fin.cons g w.1,Fin.cons s (fun j => s+w.2 j)))
        ∂(wordMeasure T.measure m).prod volume
    have hz (t : ℝ) (hlt : T.time x < t) (hB : B ≤ t) : q g t = 0 :=
      (hs g t hlt).zero_of_late T ht hF ((ht x g t hlt).symm ▸ hB)
    have hm : MeasurePreserving (MeasurableEquiv.addRight (T.time x)) volume volume :=
      measurePreserving_add_right volume (T.time x)
    rw [ray_eq_bounded _ _ _ hz,← hm.setIntegral_preimage_emb
      (MeasurableEquiv.addRight _).measurableEmbedding,shiftedInterval,integral_Icc_eq_integral_Ioo]
    have hq' : IntegrableOn (q g ∘ MeasurableEquiv.addRight (T.time x)) (Ioo 0 (B-T.time x)) := by
      rw [← shiftedInterval]
      exact (hm.integrableOn_comp_preimage (MeasurableEquiv.addRight _).measurableEmbedding).mpr
        ((hq.1 g).mono_set Ioo_subset_Ioi_self)
    rw [← Lg.integral_comp_comm hq']
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hg] with s hS hIs
    let y := T.next x g (s+T.time x)
    have hpos : T.time x < s+T.time x := by linarith [hS.1]
    have hy : T.time y = s+T.time x := ht x g (s+T.time x) hpos
    have hyB : T.time y < B := by rw [hy]; linarith [hS.2]
    have hshift : B-T.time y = B-T.time x-s := by rw [hy]; ring
    have hprod : T.wordTimeMeasure m y B =
        ((wordMeasure T.measure m).prod volume).restrict (univ ×ˢ orderedTimeSimplex m (B-T.time x-s)) := by
      rw [wordTimeMeasure,hshift,← Measure.prod_restrict,Measure.restrict_univ]
    have hstep (w : (Fin m → HaarLabel G) × (Fin m → ℝ)) :
        L (T.wordDensity (m+1) x F (Fin.cons g w.1,Fin.cons s (fun j => s+w.2 j))) =
          Lg (T.wordDensity m y F w) := by
      rw [wordDensity]
      simp only [Fin.cons_zero,Fin.tail_cons,Fin.cons_succ,add_sub_cancel_left,y,Lg,ContinuousLinearMap.comp_apply]
    have hi : Integrable (fun w => Lg (T.wordDensity m y F w)) (T.wordTimeMeasure m y B) := by
      rw [hprod]
      exact hIs.congr (ae_of_all _ hstep)
    change Lg (q g (s+T.time x)) = _
    rw [ih Lg hi hyB (hs g (s+T.time x) hpos),hprod]
    exact integral_congr_ae (ae_of_all _ fun w => (hstep w).symm)

end Bost.LocallyCompact.HaarTransition

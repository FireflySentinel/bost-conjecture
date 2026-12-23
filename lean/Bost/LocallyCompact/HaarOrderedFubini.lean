module

public import Bost.LocallyCompact.HaarTimeSlice
public import Bost.LocallyCompact.HaarWordCoordinates

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarWords

private def swapMiddle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) :=
  (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl A).prodCongr
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc)))).trans
    MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_swapMiddle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SigmaFinite a] [SigmaFinite b] [SigmaFinite c] [SigmaFinite d] :
    MeasurePreserving swapMiddle ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc
  have h₃ : MeasurePreserving (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B) (b.prod c) (c.prod b) :=
    measurePreserving_swap
  have h₄ := measurePreserving_prodAssoc c b d
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id a).prod (h₄.comp ((h₃.prod (MeasurePreserving.id d)).comp h₂))).comp h₁)

variable {G V : Type*} [MeasurableSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem orderedHaar_head (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (1+m) → HaarLabel G) × (Fin (1+m) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T)))) :
    let s := (wordMeasure ν m).prod (volume : Measure (Fin m → ℝ))
    let r := (wordMeasure ν 1).prod (volume : Measure (Fin 1 → ℝ))
    let I := (Set.univ : Set (Fin 1 → HaarLabel G)) ×ˢ ((fun t : Fin 1 → ℝ => t 0) ⁻¹' Icc 0 T)
    let f' (z : (Fin 1 → HaarLabel G) × (Fin 1 → ℝ)) (w : (Fin m → HaarLabel G) × (Fin m → ℝ)) :=
      f (wordAppend 1 m (z.1,w.1),timeSplice 1 m (z.2,w.2))
    let F := fun z : (Fin 1 → HaarLabel G) × (Fin 1 → ℝ) =>
      ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-z.2 0),
        f' z w ∂s
    (∀ᵐ z ∂r.restrict I, IntegrableOn (f' z) (Set.univ ×ˢ orderedTimeSimplex m (T-z.2 0)) s) ∧
    IntegrableOn F I r ∧
    (∫ z, f z ∂(wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T))) =
    ∫ z in I, F z ∂r := by
  dsimp only
  let H := Fin (1+m) → HaarLabel G
  let U := Fin (1+m) → ℝ
  let X := (Fin 1 → HaarLabel G) × (Fin 1 → ℝ)
  let Y := (Fin m → HaarLabel G) × (Fin m → ℝ)
  let r := (wordMeasure ν 1).prod (volume : Measure (Fin 1 → ℝ))
  let s := (wordMeasure ν m).prod (volume : Measure (Fin m → ℝ))
  let E := (Set.univ : Set H) ×ˢ orderedTimeSimplex (1+m) T
  let I := (Set.univ : Set (Fin 1 → HaarLabel G)) ×ˢ ((fun t : Fin 1 → ℝ => t 0) ⁻¹' Icc 0 T)
  let J := fun z : X => (Set.univ : Set (Fin m → HaarLabel G)) ×ˢ orderedTimeSimplex m (T-z.2 0)
  let g := swapMiddle.trans ((wordAppend (G := G) 1 m).prodCongr (timeSplice 1 m))
  let F := (E.indicator f) ∘ g
  have hE : MeasurableSet E := MeasurableSet.univ.prod (isCompact_orderedTimeSimplex (1+m) T).measurableSet
  have hprod : ((wordMeasure ν (1+m)).prod (volume : Measure U)).restrict E =
      (wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T)) := by
    rw [show E = (Set.univ : Set H) ×ˢ orderedTimeSimplex (1+m) T from rfl,
      ← Measure.prod_restrict,Measure.restrict_univ]
  have hI : MeasurableSet I := MeasurableSet.univ.prod ((measurable_pi_apply 0) measurableSet_Icc)
  have hJ (z : X) : MeasurableSet (J z) :=
    MeasurableSet.univ.prod (isCompact_orderedTimeSimplex m (T-z.2 0)).measurableSet
  have hg : MeasurePreserving g (r.prod s) ((wordMeasure ν (1+m)).prod (volume : Measure U)) := by
    have ht : MeasurePreserving (timeSplice 1 m) ((volume : Measure (Fin 1 → ℝ)).prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact volumePreserving_timeSplice 1 m
    exact ((measurePreserving_wordAppend ν 1 m).prod ht).comp (measurePreserving_swapMiddle _ _ _ _)
  have hF : Integrable F (r.prod s) := by
    apply hg.integrable_comp_of_integrable
    apply (integrable_indicator_iff hE).mpr
    change Integrable f (((wordMeasure ν (1+m)).prod volume).restrict E)
    rwa [hprod]
  have hmem (z : X) (w : Y) : g (z,w) ∈ E ↔ z ∈ I ∧ w ∈ J z := by
    change (True ∧ timeSplice 1 m (z.2,w.2) ∈ orderedTimeSimplex (1+m) T) ↔
      (True ∧ z.2 0 ∈ Icc 0 T) ∧ (True ∧ w.2 ∈ orderedTimeSimplex m (T-z.2 0))
    simp only [true_and]
    exact mem_orderedTimeSimplex_head m T (z.2,w.2)
  let L := fun z : X => ∫ w in J z, f (g (z,w)) ∂s
  have hInner (z : X) : (∫ w, F (z,w) ∂s) = I.indicator L z := by
    by_cases hz : z ∈ I
    · rw [indicator_of_mem hz]
      change _ = ∫ w in J z, f (g (z,w)) ∂s
      rw [← integral_indicator (hJ z)]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      change E.indicator f (g (z,w)) = (J z).indicator (fun w : Y => f (g (z,w))) w
      by_cases hw : w ∈ J z
      · rw [indicator_of_mem ((hmem z w).mpr ⟨hz,hw⟩),indicator_of_mem hw]
      · rw [indicator_of_notMem (fun hm => hw ((hmem z w).mp hm).2),indicator_of_notMem hw]
    · rw [indicator_of_notMem hz]
      have hz' (w : Y) : F (z,w) = 0 :=
        indicator_of_notMem (fun hm => hz ((hmem z w).mp hm).1) _
      simp only [hz',integral_zero]
  have hL : IntegrableOn L I r := by
    apply (integrable_indicator_iff hI).mp
    have hh := hF.integral_prod_left
    simp_rw [hInner] at hh
    exact hh
  refine ⟨?_,hL,?_⟩
  · filter_upwards [ae_restrict_of_ae (s := I) hF.prod_right_ae,ae_restrict_mem hI] with z hz hzI
    apply (integrable_indicator_iff (hJ z)).mp
    refine hz.congr (ae_of_all _ fun w => ?_)
    change E.indicator f (g (z,w)) = (J z).indicator (fun w : Y => f (g (z,w))) w
    by_cases hw : w ∈ J z
    · rw [indicator_of_mem ((hmem z w).mpr ⟨hzI,hw⟩),indicator_of_mem hw]
    · rw [indicator_of_notMem (fun hm => hw ((hmem z w).mp hm).2),indicator_of_notMem hw]
  ·
    calc
      _ = ∫ z, F z ∂r.prod s := by
        change _ = ∫ z, E.indicator f (g z) ∂r.prod s
        rw [hg.integral_comp g.measurableEmbedding,integral_indicator hE,hprod]
      _ = ∫ z, ∫ w, F (z,w) ∂s ∂r := integral_prod F hF
      _ = _ := by
        change _ = ∫ z in I, L z ∂r
        simp_rw [hInner]
        exact integral_indicator hI

omit [CompleteSpace V] in
theorem integral_orderedHaar_head (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (1+m) → HaarLabel G) × (Fin (1+m) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T)))) :
    (∫ z, f z ∂(wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T))) =
    ∫ z : (Fin 1 → HaarLabel G) × (Fin 1 → ℝ) in Set.univ ×ˢ ((fun t : Fin 1 → ℝ => t 0) ⁻¹' Icc 0 T),
      ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-z.2 0),
        f (wordAppend 1 m (z.1,w.1),timeSplice 1 m (z.2,w.2))
        ∂(wordMeasure ν m).prod volume
      ∂(wordMeasure ν 1).prod volume := (orderedHaar_head ν m T f hf).2.2

omit [CompleteSpace V] in
private theorem orderedHaar_step (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (1+m) → HaarLabel G) × (Fin (1+m) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T)))) :
    (∀ᵐ g ∂ν, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
      IntegrableOn (fun w : (Fin m → HaarLabel G) × (Fin m → ℝ) =>
        f (wordAppend 1 m ((fun _ => g),w.1),timeSplice 1 m ((fun _ => t),w.2)))
        (Set.univ ×ˢ orderedTimeSimplex m (T-t)) ((wordMeasure ν m).prod volume)) ∧
    (∫ z, f z ∂(wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T))) =
    ∫ g, ∫ t in Icc 0 T, ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-t),
      f (wordAppend 1 m ((fun _ => g),w.1),timeSplice 1 m ((fun _ => t),w.2))
      ∂(wordMeasure ν m).prod volume ∂volume ∂ν := by
  let H := (Fin 1 → HaarLabel G) × (Fin 1 → ℝ)
  let I := (Set.univ : Set (Fin 1 → HaarLabel G)) ×ˢ ((fun t : Fin 1 → ℝ => t 0) ⁻¹' Icc 0 T)
  let s := (wordMeasure ν m).prod (volume : Measure (Fin m → ℝ))
  let r := (wordMeasure ν 1).prod (volume : Measure (Fin 1 → ℝ))
  let F : H → V := fun z => ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in
    Set.univ ×ˢ orderedTimeSimplex m (T-z.2 0), f (wordAppend 1 m (z.1,w.1),timeSplice 1 m (z.2,w.2)) ∂s
  let a := MeasurableEquiv.piUnique (fun _ : Fin 1 => HaarLabel G)
  let b := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let e := a.symm.prodCongr b.symm
  have ha : MeasurePreserving a (wordMeasure ν 1) ν := measurePreserving_piUnique _
  have hb : MeasurePreserving b volume volume := volume_preserving_piUnique _
  have he : MeasurePreserving e (ν.prod (volume : Measure ℝ)) r := (ha.symm a).prod (hb.symm b)
  have hPre : e ⁻¹' I = (Set.univ : Set (HaarLabel G)) ×ˢ Icc 0 T := by
    ext z
    rfl
  obtain ⟨hslice,hI,hF⟩ := orderedHaar_head ν m T f hf
  refine ⟨?_,?_⟩
  · have hr := he.restrict_preimage_emb e.measurableEmbedding I
    rw [hPre,← Measure.prod_restrict,Measure.restrict_univ] at hr
    exact ae_ae_of_ae_prod (hr.quasiMeasurePreserving.ae hslice)
  · change (∫ z, f z ∂(wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T))) =
      ∫ g, ∫ t in Icc 0 T, F (e (g,t)) ∂volume ∂ν
    rw [hF,← he.setIntegral_preimage_emb e.measurableEmbedding F I,hPre,← Measure.prod_restrict,Measure.restrict_univ]
    have hI' : IntegrableOn (F ∘ e) (e ⁻¹' I) (ν.prod (volume : Measure ℝ)) :=
      (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hI
    unfold IntegrableOn at hI'
    rw [hPre,← Measure.prod_restrict,Measure.restrict_univ] at hI'
    exact integral_prod _ hI'

omit [CompleteSpace V] in
theorem integral_orderedHaar_step (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (1+m) → HaarLabel G) × (Fin (1+m) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T)))) :
    (∫ z, f z ∂(wordMeasure ν (1+m)).prod (volume.restrict (orderedTimeSimplex (1+m) T))) =
    ∫ g, ∫ t in Icc 0 T, ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-t),
      f (wordAppend 1 m ((fun _ => g),w.1),timeSplice 1 m ((fun _ => t),w.2))
      ∂(wordMeasure ν m).prod volume ∂volume ∂ν := (orderedHaar_step ν m T f hf).2

omit [CompleteSpace V] in
theorem orderedHaar_cons (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (m+1) → HaarLabel G) × (Fin (m+1) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (m+1)).prod (volume.restrict (orderedTimeSimplex (m+1) T)))) :
    (∀ᵐ g ∂ν, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
      IntegrableOn (fun w : (Fin m → HaarLabel G) × (Fin m → ℝ) =>
        f (Fin.cons g w.1,Fin.cons t (fun j => t+w.2 j)))
        (Set.univ ×ˢ orderedTimeSimplex m (T-t)) ((wordMeasure ν m).prod volume)) ∧
    (∫ z, f z ∂(wordMeasure ν (m+1)).prod (volume.restrict (orderedTimeSimplex (m+1) T))) =
    ∫ g, ∫ t in Icc 0 T, ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-t),
      f (Fin.cons g w.1,Fin.cons t (fun j => t+w.2 j)) ∂(wordMeasure ν m).prod volume ∂volume ∂ν := by
  let h := finCongr (Nat.add_comm 1 m)
  let a := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) => HaarLabel G) h
  let b := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) => ℝ) h
  let e := a.prodCongr b
  have ha : MeasurePreserving a (wordMeasure ν (1+m)) (wordMeasure ν (m+1)) :=
    measurePreserving_piCongrLeft (fun _ => ν) h
  have hb : MeasurePreserving b volume volume := volume_measurePreserving_piCongrLeft _ h
  have hbApply (w : Fin (1+m) → ℝ) (j : Fin (m+1)) : b w j = w (h.symm j) := by
    rw [← h.apply_symm_apply j,MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
  have hPre : b ⁻¹' orderedTimeSimplex (m+1) T = orderedTimeSimplex (1+m) T := by
    ext w
    refine ⟨fun hw => ⟨?_,?_⟩,fun hw => ⟨?_,?_⟩⟩
    · intro i j hij
      have hh := hw.1 (show h i ≤ h j from hij)
      simpa only [hbApply,Equiv.symm_apply_apply] using hh
    · intro i
      simpa only [hbApply,Equiv.symm_apply_apply] using hw.2 (h i)
    · intro i j hij
      simpa only [hbApply] using hw.1 (show h.symm i ≤ h.symm j from hij)
    · intro i
      simpa only [hbApply] using hw.2 (h.symm i)
  have hbr : MeasurePreserving b (volume.restrict (orderedTimeSimplex (1+m) T))
      (volume.restrict (orderedTimeSimplex (m+1) T)) :=
    by simpa only [hPre] using hb.restrict_preimage_emb b.measurableEmbedding (orderedTimeSimplex (m+1) T)
  have he := ha.prod hbr
  have h₀ : h.symm (0 : Fin (m+1)) = (0 : Fin 1).castAdd m := Fin.ext rfl
  have h₁ (i : Fin m) : h.symm i.succ = i.natAdd 1 := by
    apply Fin.ext
    change i.val+1 = 1+i.val
    omega
  have haz (w : Fin (1+m) → HaarLabel G) (j : Fin (m+1)) : a w j = w (h.symm j) := by
    rw [← h.apply_symm_apply j,MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
  have hstep (g : HaarLabel G) (t : ℝ) (w : (Fin m → HaarLabel G) × (Fin m → ℝ)) :
      e (wordAppend 1 m ((fun _ => g),w.1),timeSplice 1 m ((fun _ => t),w.2)) =
        (Fin.cons g w.1,Fin.cons t (fun j => t+w.2 j)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change a (wordAppend 1 m ((fun _ => g),w.1)) i = Fin.cons (α := fun _ => HaarLabel G) g w.1 i
      rw [haz]
      induction i using Fin.cases with
      | zero => rw [h₀,wordAppend_eq_append,Fin.append_left,Fin.cons_zero]
      | succ i => rw [h₁,wordAppend_eq_append,Fin.append_right,Fin.cons_succ]
    · change b (timeSplice 1 m ((fun _ => t),w.2)) i =
        Fin.cons (α := fun _ => ℝ) t (fun j => t+w.2 j) i
      rw [hbApply]
      induction i using Fin.cases with
      | zero => rw [h₀,timeSplice_left,Fin.cons_zero]
      | succ i =>
        rw [h₁,timeSplice_right,Fin.cons_succ]
        simp only [lastAbsolute,dite_eq_left Nat.one_pos]
  obtain ⟨hslice,hint⟩ := orderedHaar_step ν m T (f ∘ e) (he.integrable_comp_of_integrable hf)
  refine ⟨by simpa only [Function.comp_apply,hstep] using hslice,?_⟩
  rw [← he.integral_comp e.measurableEmbedding]
  refine hint.trans ?_
  simp only [Function.comp_apply,hstep]

omit [CompleteSpace V] in
theorem integral_orderedHaar_cons (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (m+1) → HaarLabel G) × (Fin (m+1) → ℝ) → V)
    (hf : Integrable f ((wordMeasure ν (m+1)).prod (volume.restrict (orderedTimeSimplex (m+1) T)))) :
    (∫ z, f z ∂(wordMeasure ν (m+1)).prod (volume.restrict (orderedTimeSimplex (m+1) T))) =
    ∫ g, ∫ t in Icc 0 T, ∫ w : (Fin m → HaarLabel G) × (Fin m → ℝ) in Set.univ ×ˢ orderedTimeSimplex m (T-t),
      f (Fin.cons g w.1,Fin.cons t (fun j => t+w.2 j)) ∂(wordMeasure ν m).prod volume ∂volume ∂ν :=
  (orderedHaar_cons ν m T f hf).2

end Bost.LocallyCompact.HaarWords

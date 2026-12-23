module

public import Bost.LocallyCompact.HaarWordCoordinates
public import Bost.LocallyCompact.HaarTimeSimplex

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {G V : Type*} [MeasurableSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private def terminalAppend (m : ℕ) : ((Fin m → HaarLabel G) × HaarLabel G) ≃ᵐ (Fin (m+1) → HaarLabel G) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique (fun _ : Fin 1 => HaarLabel G)).symm).trans
    (wordAppend m 1)

private theorem terminalAppend_apply (m : ℕ) (z : (Fin m → HaarLabel G) × HaarLabel G) :
    terminalAppend m z = Fin.snoc z.1 z.2 := by
  change wordAppend m 1 (z.1,fun _ => z.2) = Fin.snoc z.1 z.2
  rw [wordAppend_eq_append]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : Fin.last m = (0:Fin 1).natAdd m := Fin.ext (by simp)
    rw [h,Fin.append_right,← h,Fin.snoc_last]
  · exact (Fin.append_left z.1 (fun _ : Fin 1 => z.2) j).trans (Fin.snoc_castSucc (α := fun _ : Fin (m+1) => HaarLabel G) z.2 z.1 j).symm

private theorem terminalAppend_measure (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) :
    MeasurePreserving (terminalAppend m) ((wordMeasure ν m).prod ν) (wordMeasure ν (m+1)) := by
  have h : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => HaarLabel G)) (wordMeasure ν 1) ν :=
    measurePreserving_piUnique _
  exact (measurePreserving_wordAppend ν m 1).comp
    ((MeasurePreserving.id (wordMeasure ν m)).prod (h.symm (MeasurableEquiv.piUnique _)))

theorem map_terminalWord (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ) :
    ((((wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m T))).prod ν).map
      (fun z : ((Fin m → HaarLabel G) × (Fin m → ℝ)) × HaarLabel G =>
        (Fin.snoc z.1.1 z.2,durationMap z.1.2))) =
      (wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  let W := Fin m → HaarLabel G
  let R := Fin m → ℝ
  let τ := volume.restrict (orderedTimeSimplex m T)
  let ξ := wordMeasure ν m
  let e : (W × R) × HaarLabel G ≃ᵐ (W × HaarLabel G) × R :=
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl W).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
  let : IsFiniteMeasure τ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_orderedTimeSimplex m T).measure_lt_top⟩
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : R × HaarLabel G ≃ᵐ HaarLabel G × R)
      (τ.prod ν) (ν.prod τ) := measurePreserving_swap
  have he : MeasurePreserving e ((ξ.prod τ).prod ν) ((ξ.prod ν).prod τ) :=
    ((measurePreserving_prodAssoc ξ ν τ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id ξ).prod hswap).comp (measurePreserving_prodAssoc ξ τ ν))
  have hmap : (fun z : (W × R) × HaarLabel G => (Fin.snoc z.1.1 z.2,durationMap z.1.2)) =
      Prod.map (terminalAppend m) (durationMap (m := m)) ∘ e := by
    funext z
    change (Fin.snoc z.1.1 z.2,durationMap z.1.2) =
      (terminalAppend m (z.1.1,z.2),durationMap z.1.2)
    rw [terminalAppend_apply]
  rw [hmap,← Measure.map_map ((terminalAppend m).measurable.prodMap (measurable_durationMap m)) he.measurable,
    he.map_eq,← Measure.map_prod_map _ _ (terminalAppend m).measurable (measurable_durationMap m),
    (terminalAppend_measure ν m).map_eq]
  rfl

theorem measurable_terminalWord (m : ℕ) :
    Measurable (fun z : ((Fin m → HaarLabel G) × (Fin m → ℝ)) × HaarLabel G =>
      (Fin.snoc (α := fun _ : Fin (m+1) => HaarLabel G) z.1.1 z.2,durationMap z.1.2)) := by
  have he (z : ((Fin m → HaarLabel G) × (Fin m → ℝ)) × HaarLabel G) :
      Fin.snoc (α := fun _ : Fin (m+1) => HaarLabel G) z.1.1 z.2 = terminalAppend m (z.1.1,z.2) :=
    (terminalAppend_apply m (z.1.1,z.2)).symm
  simp_rw [he]
  exact ((terminalAppend m).measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_durationMap m).comp (measurable_snd.comp measurable_fst))

omit [CompleteSpace V] in
theorem integral_terminalWord (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m : ℕ) (T : ℝ)
    (f : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → V) (hf : StronglyMeasurable f) :
    (∫ z : ((Fin m → HaarLabel G) × (Fin m → ℝ)) × HaarLabel G,
      f (Fin.snoc z.1.1 z.2,durationMap z.1.2)
        ∂((wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m T))).prod ν) =
      ∫ z, f z ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  rw [← integral_map_of_stronglyMeasurable (measurable_terminalWord m) hf,map_terminalWord]

end Bost.LocallyCompact.HaarWords

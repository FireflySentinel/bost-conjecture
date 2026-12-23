module

public import Bost.LocallyCompact.HaarScalarTestAlgebra
public import Bost.LocallyCompact.HaarMarkedColumns
public import Bost.LocallyCompact.CosetReducedCutLabels

@[expose] public section

noncomputable section
open Set Bost.An Bost.An.Ops

namespace Bost.LocallyCompact.HaarWords

open Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [DecidableEq X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem dCylinderWedge_markedReadout {d : ℕ} (E : Fin d → ℝ → ℝ)
    (hE : ∀ j, Differentiable ℝ (E j)) (o : X) (a : Fin d → X)
    (x : History G) (c : G) (v : ℤ → ℝ) (I : Finset ℤ)
    (hI : I.card = d) (hOld : ∀ i ∈ I, i ≠ 0) (w : WindowCoordinates X)
    (hs : StrictMonoOn (fun i => v i-v 0) I) (ht : StrictMonoOn (fun j => (w.2.2 j).1) (Iio w.2.1))
    (hc : (windowMarks I (fun i => v i-v 0) w).card = d)
    (hLabels : ∀ j : Fin d,
      let i := I.orderEmbOfFin hI j
      let k := (windowMarks I (fun i => v i-v 0) w).orderEmbOfFin hc j
      beforeWindowCut w k = c⁻¹ • (x.b i • o) ∧ afterWindowCut w k = c⁻¹ • (x.b (i+1) • o)) :
    (List.ofFn fun j => Gr.d (cosetCylinderState (E j) o (a j) x c) v).prod I =
      windowExterior (fun j s => deriv (E j) (-s)) a (w,windowMarks I (fun i => v i-v 0) w) := by
  rw [dCylinderWedge_entry E hE o a x c v I hI hOld,windowExterior,dite_eq_left hc]
  congr 1
  ext j k
  let i := I.orderEmbOfFin hI k
  let l := (windowMarks I (fun i => v i-v 0) w).orderEmbOfFin hc k
  have hcut : (w.2.2 l).1 = v i-v 0 := by
    subst d
    exact windowMarks_time_order I (fun i => v i-v 0) w hs ht hc k
  have hl := hLabels k
  simp only [Matrix.of_apply,windowCutDerivative,i,l,hcut,cosetIndicator,mul_smul]
  rw [hl.1,hl.2,neg_sub]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem dCylinderWedge_reducedReadout {d : ℕ} (E : Fin d → ℝ → ℝ)
    (hE : ∀ j, Differentiable ℝ (E j)) (hSupp : ∀ j, Function.support (deriv (E j)) ⊆ Ioo 0 1)
    (o : X) (a : Fin d → X) (x : History G) (c : G) (v : ℤ → ℝ) (I : Finset ℤ)
    (hI : I.card = d) (hOld : ∀ i ∈ I, i ≠ 0) (hs : StrictMonoOn (fun i => v i-v 0) I)
    (p : Timeline X) (hp : p.cuts.Pairwise fun e f => e.1 < f.1)
    (hfull : ∀ i ∈ I,
      (v i-v 0,c⁻¹ • (x.b i • o),c⁻¹ • (x.b (i+1) • o)) ∈ cutLabels p.initial p.cuts) :
    let w := windowCoordinates o (reduceWindow (-1) 0 p)
    (List.ofFn fun j => Gr.d (cosetCylinderState (E j) o (a j) x c) v).prod I =
      windowExterior (fun j s => deriv (E j) (-s)) a (w,windowMarks I (fun i => v i-v 0) w) := by
  let q := reduceWindow (-1) 0 p
  let w := windowCoordinates o q
  let time := fun i : ℤ => v i-v 0
  let m := windowMarks I time w
  change _ = windowExterior (fun j s => deriv (E j) (-s)) a (w,m)
  have ht : StrictMonoOn (fun j => (w.2.2 j).1) (Iio w.2.1) := by
    intro j hj k hk hjk
    have hq := List.pairwise_iff_getElem.mp (pairwise_reduceWindowCuts (-1) 0 p.initial p.cuts hp)
    change j < q.cuts.length at hj
    change k < q.cuts.length at hk
    simp only [w,windowCoordinates,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,Option.getD_some]
    exact hq j k hj hk hjk
  by_cases hm : m.card = d
  · apply dCylinderWedge_markedReadout E hE o a x c v I hI hOld w hs ht hm
    intro j
    let i := I.orderEmbOfFin hI j
    let k := m.orderEmbOfFin hm j
    have hk : k < w.2.1 := ((mem_windowMarks I time w k).mp (m.orderEmbOfFin_mem hm j)).1
    have hcut : (w.2.2 k).1 = time i := by
      subst d
      exact windowMarks_time_order I time w hs ht hm j
    exact reducedWindow_labels_at_time o (-1) 0 p hp (hfull i (I.orderEmbOfFin_mem hI j)) k hk hcut
  · have hbad : ∃ i ∈ I, ¬ ((-1:ℝ) < time i ∧ time i < 0 ∧
      c⁻¹ • (x.b i • o) ≠ c⁻¹ • (x.b (i+1) • o)) := by
      by_contra! hgood
      apply hm
      rw [← hI]
      apply windowMarks_card_eq I time w hs.injOn ht.injOn
      intro i hi
      let cut := (time i,c⁻¹ • (x.b i • o),c⁻¹ • (x.b (i+1) • o))
      have hc : cut ∈ cutLabels q.initial q.cuts := (mem_cutLabels_reduceWindow (-1) 0 p
        (hp.imp fun h => h.le) cut).mpr ⟨hfull i hi,hgood i hi⟩
      obtain ⟨j,hj,hc'⟩ := List.mem_iff_getElem.mp hc
      have hj' : j < w.2.1 := by simpa only [w,windowCoordinates,length_cutLabels] using hj
      have he := cutLabels_getElem o q.initial q.cuts j hj'
      exact ⟨j,hj',(congrArg Prod.fst (hc'.symm.trans he))⟩
    obtain ⟨i,hi,hbad⟩ := hbad
    obtain ⟨k,hk⟩ : i ∈ Set.range (I.orderEmbOfFin hI) := by rwa [Finset.range_orderEmbOfFin]
    rw [windowExterior,dite_eq_right hm,dCylinderWedge_entry E hE o a x c v I hI hOld]
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro j
    simp only [Matrix.of_apply,hk]
    by_cases hab : (-1:ℝ) < time i ∧ time i < 0
    · have hEq : c⁻¹ • (x.b i • o) = c⁻¹ • (x.b (i+1) • o) := by
        by_contra hn
        exact hbad ⟨hab.1,hab.2,hn⟩
      simp only [cosetIndicator,mul_smul,hEq,sub_self,mul_zero]
    · have hDeriv : deriv (E j) (v 0-v i) = 0 := by
        apply Function.notMem_support.mp
        intro hn
        have h := hSupp j hn
        exact hab ⟨by dsimp only [time]; linarith [h.2],by dsimp only [time]; linarith [h.1]⟩
      rw [hDeriv,zero_mul]

end Bost.LocallyCompact.HaarWords

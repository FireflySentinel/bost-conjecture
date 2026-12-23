module

public import Bost.LocallyCompact.CosetReducedWindow
public import Bost.LocallyCompact.HaarPathKernel

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact.Timeline

variable {X : Type*}

def windowMarks {ι : Type*} (J : Finset ι) (time : ι → ℝ) (w : WindowCoordinates X) : Finset ℕ :=
  (Finset.range w.2.1).filter (fun j => ∃ i ∈ J, time i = (w.2.2 j).1)

@[simp] theorem mem_windowMarks {ι : Type*} (J : Finset ι) (time : ι → ℝ)
    (w : WindowCoordinates X) (j : ℕ) :
    j ∈ windowMarks J time w ↔ j < w.2.1 ∧ ∃ i ∈ J, time i = (w.2.2 j).1 := by
  simp [windowMarks]

theorem windowMarks_card_eq {ι : Type*} (J : Finset ι) (time : ι → ℝ) (w : WindowCoordinates X)
    (hsrc : Set.InjOn time J)
    (htgt : Set.InjOn (fun j => (w.2.2 j).1) (Set.Iio w.2.1))
    (hJ : ∀ i ∈ J, ∃ j < w.2.1, time i = (w.2.2 j).1) :
    (windowMarks J time w).card = J.card := by
  classical
  let cut := fun j => (w.2.2 j).1
  have he : (windowMarks J time w).image cut = J.image time := by
    ext s
    simp only [Finset.mem_image,mem_windowMarks]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain ⟨_,i,hi,ht⟩ := hj
      exact ⟨i,hi,ht.trans he⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,he⟩ := hJ i hi
      exact ⟨j,⟨hj,i,hi,he⟩,he.symm⟩
  have hinj : Set.InjOn cut (windowMarks J time w) :=
    htgt.mono fun j hj => ((mem_windowMarks J time w j).mp hj).1
  rw [← Finset.card_image_of_injOn hinj,he,Finset.card_image_of_injOn hsrc]

theorem windowMarks_time_order {ι : Type*} [LinearOrder ι] (J : Finset ι) (time : ι → ℝ)
    (w : WindowCoordinates X) (hs : StrictMonoOn time J)
    (ht : StrictMonoOn (fun j => (w.2.2 j).1) (Iio w.2.1))
    (hc : (windowMarks J time w).card = J.card) (i : Fin J.card) :
    (w.2.2 ((windowMarks J time w).orderEmbOfFin hc i)).1 = time (J.orderEmbOfFin rfl i) := by
  let K := windowMarks J time w
  let cut := fun j => (w.2.2 j).1
  let L := J.image time
  have hK (k : ℕ) (hk : k ∈ K) : k < w.2.1 := ((mem_windowMarks J time w k).mp hk).1
  have hcard : L.card = J.card := Finset.card_image_of_injOn hs.injOn
  have hf (k : Fin J.card) : cut (K.orderEmbOfFin hc k) ∈ L := by
    obtain ⟨_,j,hj,he⟩ := (mem_windowMarks J time w _).mp (K.orderEmbOfFin_mem hc k)
    exact Finset.mem_image.mpr ⟨j,hj,he⟩
  have hlf : StrictMono (fun k : Fin J.card => cut (K.orderEmbOfFin hc k)) := fun k l h =>
    ht (hK _ (K.orderEmbOfFin_mem hc k)) (hK _ (K.orderEmbOfFin_mem hc l)) ((K.orderEmbOfFin hc).strictMono h)
  have hls : StrictMono (fun k : Fin J.card => time (J.orderEmbOfFin rfl k)) := fun k l h =>
    hs (J.orderEmbOfFin_mem rfl k) (J.orderEmbOfFin_mem rfl l) ((J.orderEmbOfFin rfl).strictMono h)
  exact congrFun ((Finset.orderEmbOfFin_unique hcard hf hlf).trans
    (Finset.orderEmbOfFin_unique hcard (fun k => Finset.mem_image_of_mem _ (J.orderEmbOfFin_mem rfl k)) hls).symm) i

theorem measurable_windowMarks {ι Z : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (J : Finset ι) (time : ι → Z → ℝ) (htime : ∀ i ∈ J, Measurable (time i))
    (w : Z → WindowCoordinates X) (hw : Measurable w) :
    Measurable fun z => windowMarks J (fun i => time i z) (w z) := by
  rw [measurable_finset_iff]
  intro j
  apply measurableSet_setOfPred.1
  simp only [mem_windowMarks]
  refine (measurableSet_lt measurable_const hw.snd.fst).inter ?_
  have he : {z | ∃ i ∈ J, time i z = ((w z).2.2 j).1} =
      ⋃ i ∈ (J : Set ι), {z | time i z = ((w z).2.2 j).1} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,Finset.mem_coe,exists_prop]
  change MeasurableSet ({z | ∃ i ∈ J, time i z = ((w z).2.2 j).1} : Set Z)
  rw [he]
  refine MeasurableSet.biUnion J.countable_toSet fun i hi => ?_
  exact measurableSet_eq_fun (htime i hi) (((measurable_pi_apply j).comp hw.snd.snd).fst)

end Bost.LocallyCompact.Timeline

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Kernel

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq X]
  [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [MulAction G X] [ContinuousSMul G X] {m l : ℕ}

abbrev MarkedWindow (X : Type*) := Timeline.WindowCoordinates X × Finset ℕ

def markedNormalizedWindow (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ) (v : ℤ → ℝ)
    (J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : MarkedWindow X :=
  let w := Timeline.windowCoordinates o (Timeline.reduceWindow (-1) 0 (normalizedWindow (labelKey o initial u) old t))
  (w,Timeline.windowMarks J (fun i => kernelTimes v t i-∑ j, (t j:ℝ)) w)

theorem measurable_markedNormalizedWindow (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (v : ℤ → ℝ) (J : Finset ℤ) :
    Measurable fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => markedNormalizedWindow o initial old v J z.1 z.2 := by
  let Z := (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)
  let w : Z → Timeline.WindowCoordinates X := fun z => Timeline.windowCoordinates o
    (Timeline.reduceWindow (-1) 0 (normalizedWindow (labelKey o initial z.1) old z.2))
  let a (i : ℤ) (z : Z) := kernelTimes v z.2 i-∑ j, (z.2 j:ℝ)
  have hW : Measurable w := measurable_reducedNormalizedWindow (G := G) (m := m) o initial old
  have ha (i : ℤ) : Measurable (a i) := by
    refine ((continuous_kernelTimes (m := m) v i).measurable.comp measurable_snd).sub ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    have hj : Measurable (fun t : Fin m → NNReal => (t j:ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)
    exact hj.comp (measurable_snd : Measurable (Prod.snd : Z → Fin m → NNReal))
  exact hW.prodMk (Timeline.measurable_windowMarks J a (fun i _ => ha i) w hW)

def markedTerminalWeight (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ) (v : ℤ → ℝ)
    (I J : Finset ℤ) (n ζ κ V : ℝ) (variation : MarkedWindow X → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : ℝ :=
  let col := markedNormalizedWindow o initial old v J u t
  if col.2.card = J.card then ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(variation col-V)) else 0

theorem measurable_markedTerminalWeight (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (v : ℤ → ℝ) (I J : Finset ℤ) (n ζ κ V : ℝ) {variation : MarkedWindow X → ℝ} (hV : Measurable variation) :
    Measurable fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
      markedTerminalWeight o initial old v I J n ζ κ V variation z.1 z.2 := by
  let col : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → MarkedWindow X :=
    fun z => markedNormalizedWindow o initial old v J z.1 z.2
  have hc : Measurable col := measurable_markedNormalizedWindow o initial old v J
  have hcard : Measurable (Finset.card : Finset ℕ → ℕ) := measurable_of_countable _
  exact Measurable.ite (measurableSet_eq_fun (hcard.comp hc.snd) measurable_const)
    ((Real.continuous_exp.measurable.comp (((hV.comp hc).sub measurable_const).const_mul κ)).const_mul _)
    measurable_const

def markedColumnWeight (n ζ κ : ℝ) (variation : MarkedWindow X → ℝ) (y : MarkedWindow X) : ℝ :=
  (ζ*n)^y.2.card * Real.exp (κ*variation y)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X] [Countable X] in
theorem measurable_markedColumnWeight (n ζ κ : ℝ) {variation : MarkedWindow X → ℝ}
    (hV : Measurable variation) : Measurable (markedColumnWeight n ζ κ variation) := by
  have he : Measurable fun y : MarkedWindow X => (ζ*n)^y.2.card :=
    (measurable_of_countable (fun J : Finset ℕ => (ζ*n)^J.card)).comp measurable_snd
  exact he.mul (Real.continuous_exp.measurable.comp (hV.const_mul κ))

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] in
theorem one_le_markedColumnWeight {n ζ κ : ℝ} {variation : MarkedWindow X → ℝ}
    (hscale : 1 ≤ ζ*n) (hκ : 0 ≤ κ) (hV : ∀ y, 0 ≤ variation y) (y : MarkedWindow X) :
    1 ≤ markedColumnWeight n ζ κ variation y :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hscale) (Real.one_le_exp (mul_nonneg hκ (hV y)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [ContinuousSMul G X] in
theorem markedTerminalWeight_eq_div_of_card (o : X) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (v : ℤ → ℝ) (I J : Finset ℤ) (n ζ κ V : ℝ) (variation : MarkedWindow X → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (hζ : 0 < ζ*n)
    (h : (markedNormalizedWindow o initial old v J u t).2.card = J.card) :
    markedTerminalWeight o initial old v I J n ζ κ V variation u t =
      markedColumnWeight n ζ κ variation (markedNormalizedWindow o initial old v J u t) /
        ((ζ*n)^I.card*Real.exp (κ*V)) := by
  rw [markedTerminalWeight,ite_eq_left h,markedColumnWeight,h,
    show κ*(variation (markedNormalizedWindow o initial old v J u t)-V) =
      κ*variation (markedNormalizedWindow o initial old v J u t)-κ*V by ring,Real.exp_sub]
  field_simp [pow_ne_zero _ hζ.ne',Real.exp_ne_zero]

end Bost.LocallyCompact.HaarWords

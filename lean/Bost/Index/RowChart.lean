module

public import Bost.Index.RowContinuity

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Rows Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}

def clockIndices (y : RowIndex o) : Finset ℤ := (Finset.Ico (-(rowLength y:ℤ)) 0).erase 0

def rowChartClock (y₀ : RowIndex o) (y : RowIndex o) : clockIndices y₀ → ℝ := fun i => rowTimes y i

omit [MetricSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem measurable_chartClock (y₀ : RowIndex o) : Measurable (rowChartClock y₀) :=
  measurable_pi_iff.mpr fun i => measurable_rowTimes i.val

def chartCoefficient (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ b : ℝ)
    (y₀ : RowIndex o) (clock : clockIndices y₀ → ℝ) (m : ℕ) (J : WordMark m)
    (p : RowIndex o × WordLayerDomain G m) : ℝ :=
  let z := p.2
  let y' := readRow o m J.val z
  open scoped Classical in
  if z ∈ LongSet m ∧ y'.val.2.card = J.val.card then
    (ζ*n)^J.val.card/(ζ*n)^(rowMarks y₀).card *
      Real.exp (κ * (coordinateVariation o y'.val.1.val - coordinateVariation o y₀.val.1.val) -
        b * totalLength (displacement o) (m+1) z.1) *
      residualWordCoefficient kind C (rowHistory σ y₀)
        (Function.updateFinset (rowTimes y₀) (clockIndices y₀) clock) (rowMarks y₀) J.val z.1 z.2
  else 0

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
omit [T2Space G] in
theorem chartCoefficient_eq (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ b : ℝ)
    {y₀ y : RowIndex o} (hlabel : rowLabelKey y₀ = rowLabelKey y) (hmarks : rowMarks y₀ = rowMarks y)
    (hvar : coordinateVariation o y₀.val.1.val = coordinateVariation o y.val.1.val)
    (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) (a : RowIndex o) :
    chartCoefficient σ C kind n ζ κ b y₀ (rowChartClock y₀ y) m J (a,z) = rowCoefficient σ C kind n ζ κ b m J (y,z) := by
  have hlen : rowLength y = rowLength y₀ := by
    have h := congrArg List.length hlabel.symm
    simp only [rowLabelKey,List.length_ofFn,Nat.add_right_cancel_iff] at h
    exact h
  have hclock : Function.updateFinset (rowTimes y₀) (clockIndices y₀) (rowChartClock y₀ y) = rowTimes y := by
    funext i
    have he := congrFun (rowTimes_eq_update hlen).symm i
    by_cases hi : i ∈ clockIndices y₀
    · simp [Function.updateFinset,hi,rowChartClock]
    · have hi' : i ∉ (Finset.Ico (-(rowLength y:ℤ)) 0).erase 0 := by simpa only [clockIndices,hlen] using hi
      rw [Function.updateFinset,dite_eq_right hi'] at he
      rw [Function.updateFinset,dite_eq_right hi]
      exact he
  simp only [chartCoefficient,rowCoefficient,hmarks,hvar,rowHistory_eq_of_key σ hlabel,hclock]

omit [IsIsometricSMul G X] in
omit [T2Space G] [MeasurableSingletonClass X] in
theorem continuous_chartCoefficient {T : Type*} [TopologicalSpace T]
    (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ b : ℝ) (y₀ : RowIndex o)
    (clock : T → clockIndices y₀ → ℝ) (hc : Continuous clock) (τ : T → ℝ) (hτ : Continuous τ)
    (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) (a : RowIndex o) :
    Continuous (fun t => chartCoefficient σ (C.scale (τ t)) kind n ζ κ b y₀ (clock t) m J (a,z)) := by
  classical
  unfold chartCoefficient
  dsimp only
  split_ifs
  · exact continuous_const.mul (continuous_residualWordCoefficient_deformed kind C (rowHistory σ y₀) (rowTimes y₀)
      (rowMarks y₀) J.val (Finset.Ico (-(rowLength y₀:ℤ)) 0) z.1 hτ hc continuous_const)
  · exact continuous_const

omit [T2Space G] [IsIsometricSMul G X] in
theorem measurable_chartCoefficient (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o)
    (kind : ResidualKind) (n ζ κ b : ℝ) (y₀ : RowIndex o) (clock : clockIndices y₀ → ℝ)
    (m : ℕ) (J : WordMark m) : Measurable (chartCoefficient σ C kind n ζ κ b y₀ clock m J) := by
  classical
  let v := Function.updateFinset (rowTimes y₀) (clockIndices y₀) clock
  let key := wordCosetKey (G := G) (m := m) o
  let base : (Fin (m+2) → X) → (Fin (m+1) → HaarLabel G) := fun k => if h : k ∈ range key then Classical.choose h else fun _ => HaarLabel.star
  have hkey : ∀ u, key (base (key u)) = key u := by
    intro u
    have h : key u ∈ range key := mem_range_self u
    rw [show base (key u) = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  let F : (WordLayerDomain G m) × (Fin (m+2) → X) → ℝ := fun p =>
    residualWordCoefficient kind C (rowHistory σ y₀) v (rowMarks y₀) J.val (base p.2) p.1.2
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    have hc := continuous_residualWordCoefficient_deformed kind C (rowHistory σ y₀) (rowTimes y₀)
      (rowMarks y₀) J.val (Finset.Ico (-(rowLength y₀:ℤ)) 0) (base k)
      (τ := fun _ : Fin m → NNReal => 1) (initial := fun _ => clock) (duration := id)
      continuous_const continuous_const continuous_id
    have hc' : Continuous (fun t : Fin m → NNReal => residualWordCoefficient kind C (rowHistory σ y₀) v (rowMarks y₀) J.val (base k) t) := by
      simpa only [Conn.scale_one,id_eq,v,clockIndices] using hc
    exact hc'.measurable.comp measurable_snd
  have hm : Measurable fun z : WordLayerDomain G m =>
      residualWordCoefficient kind C (rowHistory σ y₀) v (rowMarks y₀) J.val z.1 z.2 := by
    have hh := hF.comp (measurable_id.prodMk ((measurable_wordCosetKey o).comp measurable_fst))
    convert hh using 1
    funext z
    apply residualWordCoefficient_congr hC
    intro i
    by_cases hi : 0 < i
    · rw [kernelLabels_wordPrefix _ _ hi,kernelLabels_wordPrefix _ _ hi]
      exact congrFun (hkey z.1).symm _
    · simp [kernelLabels,extendB,le_of_not_gt hi]
  have hread : Measurable (fun z : RowIndex o × WordLayerDomain G m => readRow o m J.val z.2) :=
    (measurable_readRow (G := G) o m J.val).comp measurable_snd
  have hmark : Measurable fun y : RowIndex o => y.val.2.card :=
    (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp (measurable_snd.comp measurable_subtype_coe)
  unfold chartCoefficient
  dsimp only
  refine Measurable.ite ((measurableSet_longSet m).preimage measurable_snd |>.inter
    (measurableSet_eq_fun (hmark.comp hread) measurable_const)) ?_ measurable_const
  refine (measurable_const.mul (Real.measurable_exp.comp ?_)).mul (hm.comp measurable_snd)
  exact (((measurable_rowVariation.comp hread).sub measurable_const).const_mul κ).sub ((measurable_lengthOf o m).comp measurable_snd |>.const_mul b)

def SameChart (y₀ y : RowIndex o) : Prop :=
    rowLabelKey y₀ = rowLabelKey y ∧ rowMarks y₀ = rowMarks y ∧
      coordinateVariation o y₀.val.1.val = coordinateVariation o y.val.1.val

def clockClosure (y₀ : RowIndex o) (E : Set (RowIndex o)) : Set (clockIndices y₀ → ℝ) := closure (rowChartClock y₀ '' E)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem chartClock_mem_closure {y₀ y : RowIndex o} {E : Set (RowIndex o)} (hy : y ∈ E) :
    rowChartClock y₀ y ∈ clockClosure y₀ E := subset_closure ⟨y,hy,rfl⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem isCompact_clockClosure (y₀ : RowIndex o) (E : Set (RowIndex o)) (hE : ∀ y ∈ E, SameChart y₀ y) :
    IsCompact (clockClosure y₀ E) := by
  classical
  refine (isCompact_Icc (a := fun _ : clockIndices y₀ => (-1:ℝ)) (b := fun _ => (0:ℝ))).closure_of_subset ?_
  rintro _ ⟨y,hy,rfl⟩
  have hlen : rowLength y = rowLength y₀ := by
    have h := congrArg List.length (hE y hy).1.symm
    simp only [rowLabelKey,List.length_ofFn,Nat.add_right_cancel_iff] at h
    exact h
  constructor <;> intro i
  · have hi := Finset.mem_Ico.mp (Finset.mem_erase.mp i.property).2
    rw [← hlen] at hi
    let j : Fin (rowLength y) := ⟨(i.val+rowLength y).toNat, by omega⟩
    have he : (j:ℤ)-rowLength y = i.val := by dsimp [j]; omega
    change -1 ≤ rowTimes y i.val
    rw [← he,rowTimes_old]
    exact (rowOld_mem y j).1.le
  · have hi := Finset.mem_Ico.mp (Finset.mem_erase.mp i.property).2
    rw [← hlen] at hi
    let j : Fin (rowLength y) := ⟨(i.val+rowLength y).toNat, by omega⟩
    have he : (j:ℤ)-rowLength y = i.val := by dsimp [j]; omega
    change rowTimes y i.val ≤ 0
    rw [← he,rowTimes_old]
    exact rowOld_nonpos y j

open Bost.LocallyCompact.VectorKernelSampling

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [IsIsometricSMul G X] in
omit [T2Space G] in
theorem continuous_rowChart_extension (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D)
    (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ b : ℝ)
    (y₀ : RowIndex o) (E : Set (RowIndex o)) (hE : ∀ y ∈ E, SameChart y₀ y)
    {M : ℝ≥0} (A : ∀ τ : Icc (0:ℝ) 1, Admissible o Λ (rowCoefficient σ (C.scale τ.val) kind n ζ κ b) M)
    (hC : ∀ τ : Icc (0:ℝ) 1, (C.scale τ.val).RespectsCosetLabels o)
    (K Dm : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hD0 : ∀ m, 0 ≤ Dm m)
    (hK : ∀ (τ : Icc (0:ℝ) 1) m J (y : RowIndex o) z, |rowCoefficient σ (C.scale τ.val) kind n ζ κ b m J (y,z)| ≤ K m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(Λ m).variation univ ≤ ENNReal.ofReal (Dm m))
    (hs : Summable fun m => (2:ℝ)^m*Dm m) :
    ∃ F : Icc (0:ℝ) 1 × clockClosure y₀ E → FiniteVariationRow (RowIndex o) D, Continuous F ∧
      ∀ (τ : Icc (0:ℝ) 1) (y : RowIndex o) (hy : y ∈ E),
        F (τ,⟨rowChartClock y₀ y,chartClock_mem_closure hy⟩) = (A τ).rows.toFiniteVariation y := by
  let T := Icc (0:ℝ) 1 × clockClosure y₀ E
  let k : T → (m : ℕ) → WordMark m → RowIndex o × WordLayerDomain G m → ℝ := fun t =>
    chartCoefficient σ (C.scale t.1.val) kind n ζ κ b y₀ t.2.val
  have hcont (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) (a : RowIndex o) : Continuous (fun t : T => k t m J (a,z)) :=
    continuous_chartCoefficient σ C kind n ζ κ b y₀ (fun t : T => t.2.val) (continuous_subtype_val.comp continuous_snd)
      (fun t => t.1.val) (continuous_subtype_val.comp continuous_fst) m J z a
  have hk (t : T) (m : ℕ) (J : WordMark m) (a : RowIndex o) (z : WordLayerDomain G m) : |k t m J (a,z)| ≤ K m := by
    let f := fun clock : clockIndices y₀ → ℝ => chartCoefficient σ (C.scale t.1.val) kind n ζ κ b y₀ clock m J (a,z)
    have hf : Continuous f := continuous_chartCoefficient σ C kind n ζ κ b y₀ id continuous_id (fun _ => t.1.val) continuous_const m J z a
    have hclosed : IsClosed {clock | |f clock| ≤ K m} := isClosed_le hf.abs continuous_const
    have hsub : rowChartClock y₀ '' E ⊆ {clock | |f clock| ≤ K m} := by
      rintro _ ⟨y,hy,rfl⟩
      change |f (rowChartClock y₀ y)| ≤ K m
      rw [show f (rowChartClock y₀ y) = rowCoefficient σ (C.scale t.1.val) kind n ζ κ b m J (y,z) from
        chartCoefficient_eq σ _ kind n ζ κ b (hE y hy).1 (hE y hy).2.1 (hE y hy).2.2 m J z a]
      exact hK t.1 m J y z
    exact closure_minimal hsub hclosed t.2.property
  let Q : ℝ≥0 := ⟨∑' m, (2:ℝ)^m*Dm m, tsum_nonneg fun m => mul_nonneg (by positivity) (hD0 m)⟩
  have Ak (t : T) : Admissible o Λ (k t) Q := by
    refine admissible_of_uniform_layer_bound Dm (A ⟨0,by norm_num⟩).finite
      (fun m J => measurable_chartCoefficient σ _ (hC t.1) kind n ζ κ b y₀ t.2.val m J) hD0 ?_ hs le_rfl
    intro m J y
    calc _ ≤ ∫⁻ _ : WordLayerDomain G m, ENNReal.ofReal (K m) ∂(Λ m).variation :=
          lintegral_mono fun z => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hk t m J y z)
      _ ≤ _ := by rw [lintegral_const]; exact hc m
  refine ⟨fun t => (Ak t).rows.toFiniteVariation y₀, continuous_rows_family Λ k Ak K hK0 hk y₀ Dm hD0 hc hs
    (fun m J z => hcont m J z y₀), ?_⟩
  intro τ y hy
  apply Subtype.ext
  change (Ak (τ,⟨rowChartClock y₀ y,chartClock_mem_closure hy⟩)).rows.rows y₀ = (A τ).rows.rows y
  ext E' hE'
  rw [(Ak _).rows_apply,(A τ).rows_apply]
  apply tsum_congr
  intro m
  apply Finset.sum_congr rfl
  intro J _
  have he : (fun z => k (τ,⟨rowChartClock y₀ y,chartClock_mem_closure hy⟩) m J (y₀,z)) =
      fun z => rowCoefficient σ (C.scale τ.val) kind n ζ κ b m J (y,z) := by
    funext z
    exact chartCoefficient_eq σ _ kind n ζ κ b (hE y hy).1 (hE y hy).2.1 (hE y hy).2.2 m J z y₀
  unfold layer
  rw [he]

end Bost.Index

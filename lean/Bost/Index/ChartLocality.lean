module

public import Bost.Index.RowChart
public import Bost.Bounds.Locality

@[expose] public section

noncomputable section
open Set Function Topology MeasureTheory Metric
open scoped NNReal

namespace Bost.Index

open Bost.An Bost.An.Cn Bost.An.Ops Bost.LocallyCompact Bost.Bounds Timeline

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  [Countable X] [DecidableEq X] [DiscreteTopology X] {o : X}

def chartOld (y₀ : RowIndex o) (clock : clockIndices y₀ → ℝ) (i : Fin (rowLength y₀)) : ℝ :=
    clock ⟨(i:ℤ)-rowLength y₀, Finset.mem_erase.mpr ⟨by omega,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩⟩

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem continuous_chartOld (y₀ : RowIndex o) : Continuous (chartOld y₀) :=
  continuous_pi fun _ => continuous_apply _

omit [MetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [BorelSpace X] in
theorem chartOld_eq (y₀ y : RowIndex o) (hlen : rowLength y₀ = rowLength y) (i : Fin (rowLength y₀)) :
    chartOld y₀ (rowChartClock y₀ y) i = rowOld y (Fin.cast hlen i) := by
  change rowTimes y ((i:ℤ)-rowLength y₀) = _
  have he : (i:ℤ)-rowLength y₀ = ((Fin.cast hlen i):ℤ)-rowLength y := by simp [hlen]
  rw [he]
  exact rowTimes_old y (Fin.cast hlen i)

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [BorelSpace X] in
theorem chart_modelCuts_eq {y₀ y : RowIndex o} (h : SameChart y₀ y) :
    modelCuts (fun i => rowInitial y₀ i.succ) (chartOld y₀ (rowChartClock y₀ y)) =
      List.ofFn (fun i : Fin (rowLength y) => y.val.1.val.2.2 i) := by
  have hlen : rowLength y₀ = rowLength y := by
    have he := congrArg List.length h.1
    simp only [rowLabelKey,List.length_ofFn,Nat.add_right_cancel_iff] at he
    exact he
  apply List.ext_getElem
  · simp [modelCuts,hlen]
  · intro j hj hj'
    simp only [modelCuts,List.getElem_ofFn] at hj hj' ⊢
    apply Prod.ext
    · exact chartOld_eq y₀ y hlen ⟨j,by simpa using hj⟩
    · have he := rowLabel_eq_of_key h.1 ((j:ℤ)+1-rowLength y₀)
      have h₁ := rowLabel_initial y₀ (⟨j,by simpa using hj⟩ : Fin (rowLength y₀)).succ
      have h₂ := rowLabel_initial y (⟨j,by simpa using hj'⟩ : Fin (rowLength y)).succ
      rw [show ((j:ℤ)+1-rowLength y₀) = ((⟨j,by simpa using hj⟩ : Fin (rowLength y₀)).succ:ℤ)-rowLength y₀ by simp] at he
      rw [h₁] at he
      have hh : ((⟨j,by simpa using hj⟩ : Fin (rowLength y₀)).succ:ℤ)-rowLength y₀ =
        ((⟨j,by simpa using hj'⟩ : Fin (rowLength y)).succ:ℤ)-rowLength y := by simp [hlen]
      rw [hh,h₂] at he
      exact he

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [BorelSpace X] in
theorem chart_initial_eq {y₀ y : RowIndex o} (h : SameChart y₀ y) : rowInitial y₀ 0 = y.val.1.val.1 := by
  have hlen : rowLength y₀ = rowLength y := by
    have he := congrArg List.length h.1
    simp only [rowLabelKey,List.length_ofFn,Nat.add_right_cancel_iff] at he
    exact he
  calc rowInitial y₀ 0 = rowLabel y₀ (-(rowLength y₀:ℤ)) := by simpa using (rowLabel_initial y₀ 0).symm
    _ = rowLabel y (-(rowLength y₀:ℤ)) := rowLabel_eq_of_key h.1 _
    _ = rowInitial y 0 := by rw [hlen]; simpa using rowLabel_initial y 0
    _ = y.val.1.val.1 := rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [BorelSpace X] in
theorem monotone_chartOld {y₀ : RowIndex o} {E : Set (RowIndex o)} (hE : ∀ y ∈ E, SameChart y₀ y)
    (c : clockClosure y₀ E) : Monotone (chartOld y₀ c.val) := by
  have hc : IsClosed {clock : clockIndices y₀ → ℝ | Monotone (chartOld y₀ clock)} := by
    have he : {clock : clockIndices y₀ → ℝ | Monotone (chartOld y₀ clock)} =
        ⋂ i : Fin (rowLength y₀), ⋂ j : Fin (rowLength y₀), ⋂ (_ : i ≤ j),
          {clock | chartOld y₀ clock i ≤ chartOld y₀ clock j} := by
      ext clock
      simp [Monotone]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).comp (continuous_chartOld y₀)) ((continuous_apply j).comp (continuous_chartOld y₀))
  have hsub : rowChartClock y₀ '' E ⊆ {clock : clockIndices y₀ → ℝ | Monotone (chartOld y₀ clock)} := by
    rintro _ ⟨y,hy,rfl⟩
    intro i j hij
    have hlen : rowLength y₀ = rowLength y := by
      have he := congrArg List.length (hE y hy).1
      simp only [rowLabelKey,List.length_ofFn,Nat.add_right_cancel_iff] at he
      exact he
    rw [chartOld_eq y₀ y hlen i,chartOld_eq y₀ y hlen j,← rowTimes_old,← rowTimes_old]
    exact (rowTimes_monotone y) (by simpa using hij)
  exact closure_minimal hsub hc c.property

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem chartScore_eq {r : ℝ} {δ : ℕ → ℝ} {l : ℕ} (hδ : ∀ j, 0 < δ j)
    (hδl : ∑ j ∈ Finset.range (l+1), δ j < 1/8) {y₀ y : RowIndex o} (h : SameChart y₀ y) :
    modelScore r δ l (rowInitial y₀ 0) (fun i => rowInitial y₀ i.succ) (chartOld y₀ (rowChartClock y₀ y)) = rowScore r δ l y := by
  have h₀ := cdf_dist' hδ l
  have hwin := window_of_dist h₀ (show 0+∑ j ∈ Finset.range (l+1), δ j < 1/8 by simpa using hδl)
    (Finset.sum_nonneg fun i _ => (hδ i).le) (s := (-1/2:ℝ)) (by norm_num)
  rw [modelScore,rowScore,avg_row y (fun _ ht => hwin.1 _ (by linarith)) (by simpa using hwin.2 0 le_rfl),
    chart_modelCuts_eq h,chart_initial_eq h]

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem chartTerminal_eq {r : ℝ} {δ : ℕ → ℝ} {l : ℕ} {ρ : ℝ} (hδ : ∀ j, 0 < δ j)
    (hρ : 0 < ρ) (hδl : ρ+∑ j ∈ Finset.range (l+1), δ j < 1/8) {y₀ y : RowIndex o} (h : SameChart y₀ y) :
    modelTerminal r δ l ρ (rowInitial y₀ 0) (fun i => rowInitial y₀ i.succ) (chartOld y₀ (rowChartClock y₀ y)) = rowTerminal r δ l ρ y := by
  funext z
  unfold modelTerminal rowTerminal
  refine integral_congr_ae ((ae_timeSample_mem_Icc hρ (-1/2)).mono fun t ht => ?_)
  have hwin := window_of_dist (cdf_dist' hδ l) hδl (Finset.sum_nonneg fun i _ => (hδ i).le) ht
  dsimp only
  rw [avg_row y (fun _ hu => hwin.1 _ (by linarith)) (by simpa using hwin.2 0 le_rfl),
    chart_modelCuts_eq h,chart_initial_eq h]

end Bost.Index

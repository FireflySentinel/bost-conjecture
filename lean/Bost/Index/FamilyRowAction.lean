module

public import Bost.Index.LengthRowAction
public import Bost.Index.SummableForms

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure
open scoped Classical NNReal ENNReal Matrix.Norms.Operator

namespace Bost.Index


open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact
  Bost.LocallyCompact.HaarWords Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat
  Bost.Bounds Bost.Analytic

section Measure

variable {D Y : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [MeasurableSpace Y] [DecidableEq Y] {o : Y}

omit [DecidableEq Y] in
theorem wact_family_hasSum {ι : Type*} [Countable ι] {N : ℝ≥0}
    (Z : RowIndex o → ℝ) (hZ : ∀ y, 1 ≤ Z y) (hZm : Measurable Z)
    (K : BoundedRows (RowIndex o) D N) (g : ι → RowIndex o → D) (hg : ∀ i, StronglyMeasurable (g i))
    (u : ι → ℝ) (hu : Summable u) (hb : ∀ i y, ‖g i y‖ ≤ u i)
    (y : RowIndex o) :
    HasSum (fun i => wact Z K (g i) y) (wact Z K (fun z => ∑' i, g i z) y) := by
  let f (i : ι) (z : RowIndex o) := (Z z)⁻¹ • g i z
  have hm (i : ι) : StronglyMeasurable (f i) := hZm.inv.stronglyMeasurable.smul (hg i)
  have hB (i : ι) (z : RowIndex o) : ‖f i z‖ ≤ u i := by
    rw [show f i z = (Z z)⁻¹ • g i z from rfl,norm_smul,norm_inv,Real.norm_of_nonneg (zero_le_one.trans (hZ z))]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hZ z)) (norm_nonneg _)).trans (by simpa using hb i z)
  have hsum (z : RowIndex o) : HasSum (fun i => f i z) ((Z z)⁻¹ • ∑' i, g i z) :=
    (hu.of_norm_bounded (fun i => hb i z)).hasSum.const_smul _
  have H := VectorMeasure.hasSum_integral_of_dominated_convergence (μ := K.rows y) (B := rowMul)
    (fun i (_ : RowIndex o) => u i) (fun i => (hm i).aestronglyMeasurable) (fun i => ae_of_all _ (hB i))
    (ae_of_all _ fun _ => hu) (integrable_const (∑' i, u i)) (ae_of_all _ hsum)
  exact H.const_smul (Z y)

end Measure

section Forms

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSingletonClass X] [Countable X] {o : X}

def formRow (f : Setting.Form X D) (y : RowIndex o) : D := f (rowLabel y) (rowEvalClock y) (rowMarks y)

variable (S₀ : Setting G X Gh D)

variable {ι : Type*} [Countable ι]

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [Countable ι] in
theorem family_formRow_uniform (F : S₀.RegularFamily ι) :
    ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧ ∀ i (y : RowIndex o), ‖formRow (F.term i) y‖ ≤ u i := by
  obtain ⟨u,hu,hu₀,hU⟩ := F.summableJets 0
  refine ⟨u,hu,hu₀,fun i y => ?_⟩
  exact hU i (rowLabel y) (rowEvalClock y) (finiteJumps_rowLabel y)
    (fun j k hj _ => (rowEvalClock_openCuts y).strict.monotone hj) (rowMarks y) [] (by simp)

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [Countable ι] in
theorem family_formRow_bounded (F : S₀.RegularFamily ι) (hMeas : ∀ i, StronglyMeasurable (formRow (o := o) (F.term i)))
    (i : ι) : Bounded (formRow (o := o) (F.term i)) := by
  obtain ⟨u,_,hu₀,hU⟩ := family_formRow_uniform S₀ F
  exact ⟨hMeas i,u i,hu₀ i,hU i⟩

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [Countable ι] in
theorem family_formRow_hasSum (F : S₀.RegularFamily ι) (y : RowIndex o) :
    HasSum (fun i => formRow (F.term i) y) (formRow F.eval y) :=
  F.eval_hasSum (finiteJumps_rowLabel y) (fun _ _ hj _ => (rowEvalClock_openCuts y).strict.monotone hj) (rowMarks y)

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem family_rows_of_terms (F : S₀.RegularFamily ι) (R : S₀.RegularFamily (ℕ × ι))
    {N : ℝ≥0} (Z : RowIndex o → ℝ) (hZ : ∀ y, 1 ≤ Z y) (hZm : Measurable Z)
    (K : BoundedRows (RowIndex o) D N) (Kₘ : ℕ → BoundedRows (RowIndex o) D N)
    (hMeas : ∀ i, StronglyMeasurable (formRow (o := o) (F.term i)))
    (hTerm : ∀ m i, formRow (o := o) (R.term (m,i)) = wact Z (Kₘ m) (formRow (F.term i)))
    (hSum : ∀ i y, wact Z K (formRow (F.term i)) y = ∑' m, wact Z (Kₘ m) (formRow (F.term i)) y) :
    (∀ j, StronglyMeasurable (formRow (o := o) (R.term j))) ∧
      formRow (o := o) R.eval = wact Z K (formRow F.eval) := by
  obtain ⟨u,hu,hu₀,hU⟩ := family_formRow_uniform S₀ F
  have hb (i : ι) : Bounded (fun z => (Z z)⁻¹ • formRow (F.term i) z) := by
    refine ⟨hZm.inv.stronglyMeasurable.smul (hMeas i),u i,hu₀ i,fun y => ?_⟩
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (zero_le_one.trans (hZ y))]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hZ y)) (norm_nonneg _)).trans (by simpa using hU i y)
  constructor
  · rintro ⟨m,i⟩
    rw [hTerm m i]
    exact hZm.stronglyMeasurable.smul (BoundedRows.bounded_act (Kₘ m) (hb i)).1
  · funext y
    have he : (fun z : RowIndex o => ∑' i, formRow (F.term i) z) = formRow F.eval :=
      funext fun z => (family_formRow_hasSum S₀ F z).tsum_eq
    have hsum := wact_family_hasSum Z hZ hZm K _ hMeas u hu hU y
    rw [he] at hsum
    have h := family_formRow_hasSum S₀ R y
    have h' : HasSum (fun a : ι × ℕ => formRow (R.term (a.2,a.1)) y) (formRow R.eval y) :=
      (Equiv.prodComm ι ℕ).hasSum_iff.mpr h
    have H := h'.prod_fiberwise (g := fun i => ∑' m, formRow (R.term (m,i)) y) (fun i => by
      have hs : Summable (fun m => formRow (R.term (m,i)) y) := by
        obtain ⟨v,hv,_,hV⟩ := family_formRow_uniform S₀ R
        exact (hv.comp_injective (i := fun m : ℕ => (m,i)) (fun _ _ h => congrArg Prod.fst h)).of_norm_bounded (fun m => hV (m,i) y)
      exact hs.hasSum)
    have he' (i : ι) : (∑' m, formRow (R.term (m,i)) y) = wact Z K (formRow (F.term i)) y := by
      rw [hSum i y]
      exact tsum_congr fun m => congrFun (hTerm m i) y
    simp_rw [he'] at H
    exact H.unique hsum

end Forms

end Bost.Index

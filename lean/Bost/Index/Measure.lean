module

public import Bost.Index.Kernel
public import Bost.LocallyCompact.CosetWindowExterior
public import Bost.LocallyCompact.KernelMarkedReadout

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped NNReal ENNReal ContDiff BoundedContinuousFunction

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.Timeline Bost.LocallyCompact.VectorKernelSampling

section Weight

variable {Y D : Type*} [MeasurableSpace Y] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem eq_of_withDensity_eq (μ ν : VectorMeasure Y D) [IsFiniteMeasure μ.variation]
    [IsFiniteMeasure ν.variation] {Z : Y → ℝ} (hZ : Measurable Z) {c : ℝ} (hc : 0 < c)
    (hcZ : ∀ y, c ≤ Z y)
    (h : μ.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ) = ν.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)) :
    μ = ν := by
  have hpos : ∀ y, 0 < Z y := fun y => hc.trans_le (hcZ y)
  have hw : StronglyMeasurable fun y => (Z y)⁻¹ := hZ.inv.stronglyMeasurable
  have hwb : ∀ y, ‖(Z y)⁻¹‖ ≤ c⁻¹ := fun y => by
    rw [norm_inv, Real.norm_of_nonneg (hpos y).le]
    exact inv_anti₀ hc (hcZ y)
  ext E hE
  let F : ℕ → Set Y := fun n => E ∩ (fun y => ⌊Z y⌋₊) ⁻¹' {n}
  have hF : ∀ n, MeasurableSet (F n) := fun n => hE.inter (hZ.nat_floor (measurableSet_singleton n))
  have hd : Pairwise (Disjoint on F) := fun m n hmn => by
    refine Set.disjoint_left.2 fun y hm hn => hmn ?_
    have h1 : ⌊Z y⌋₊ = m := hm.2
    have h2 : ⌊Z y⌋₊ = n := hn.2
    exact h1.symm.trans h2
  have hU : (⋃ n, F n) = E := by
    ext y
    simp only [F, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_and_left,
      exists_eq', and_true]
  have key : ∀ (ρ : VectorMeasure Y D) [IsFiniteMeasure ρ.variation] (n : ℕ),
      ρ (F n) = ∫ᵛ y, (F n).indicator Z y ∂[lsmul ℝ ℝ; ρ.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)] := by
    intro ρ _ n
    have hb : ∀ y, ‖(F n).indicator Z y‖ ≤ n + 1 := fun y => by
      by_cases hy : y ∈ F n
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (hpos y).le]
        have h1 := Nat.lt_floor_add_one (Z y)
        have h2 : ⌊Z y⌋₊ = n := hy.2
        rw [h2] at h1
        exact h1.le
      · rw [indicator_of_notMem hy, norm_zero]
        positivity
    rw [integral_scalarDensity ρ hw hwb ((hZ.indicator (hF n)).stronglyMeasurable) (by positivity) hb]
    have he : (fun y => (F n).indicator Z y * (Z y)⁻¹) = (F n).indicator (fun _ => (1:ℝ)) := by
      funext y
      by_cases hy : y ∈ F n
      · rw [indicator_of_mem hy, indicator_of_mem hy, mul_inv_cancel₀ (hpos y).ne']
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    rw [he, VectorMeasure.integral_indicator_const _ (hF n)]
    simp
  have hn : ∀ n, μ (F n) = ν (F n) := fun n => by rw [key μ n, key ν n, h]
  rw [← hU, of_disjoint_iUnion hF hd, of_disjoint_iUnion hF hd]
  exact tsum_congr hn

end Weight

section Rows

variable {X : Type*} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X]

def Row (o : X) : Set (ReducedWindow o × Finset ℕ) := {p | p.2 ⊆ Finset.range p.1.val.2.1}

abbrev RowIndex (o : X) := ↥(Row o)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X]
  [Countable X] in
theorem measurable_length (o : X) : Measurable fun x : ReducedWindow o => x.val.2.1 :=
  measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X]
  [Countable X] in
theorem measurableSet_row (o : X) : MeasurableSet (Row o) := by
  let f : ReducedWindow o × Finset ℕ → ℕ × Finset ℕ := fun p => (p.1.val.2.1, p.2)
  have hf : Measurable f := ((measurable_length o).comp measurable_fst).prodMk measurable_snd
  exact hf (MeasurableSet.of_discrete (s := {q : ℕ × Finset ℕ | q.2 ⊆ Finset.range q.1}))

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [TopologicalSpace X] [DiscreteTopology X] in
theorem injective_coord (o : X) :
    Function.Injective fun x : ReducedWindow o => normalizedCylinderCoordinates x.val := by
  intro x y hxy
  obtain ⟨hp, hpi, hpc⟩ := decodeWindow_reduced o x.property
  obtain ⟨hq, hqi, hqc⟩ := decodeWindow_reduced o y.property
  have he := eq_of_normalizedCylinderCoordinates_eq o _ _ hp hq hpi hqi hpc hqc
    (by simpa only [windowCoordinates_decodeWindow o x.property,
      windowCoordinates_decodeWindow o y.property] using hxy)
  apply Subtype.ext
  simpa only [windowCoordinates_decodeWindow o x.property, windowCoordinates_decodeWindow o y.property]
    using congrArg (windowCoordinates o) he

omit [TopologicalSpace X] [DiscreteTopology X] in
theorem measurable_coord (o : X) :
    Measurable fun x : ReducedWindow o => normalizedCylinderCoordinates x.val :=
  measurable_normalizedCylinderCoordinates.comp measurable_subtype_coe

def windowTest {o : X} (P : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ) {d : ℕ}
    (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (y : RowIndex o) : ℝ :=
  P (normalizedCylinderCoordinates y.val.1.val) * windowExterior φ a (y.val.1.val, y.val.2)

def tests (o : X) (D : Type*) [NormedRing D] [NormedAlgebra ℝ D] : Set (RowIndex o → D) :=
  {f | ∃ P ∈ cylinderPolynomials (WindowCylinderIndex X), ∃ (d : ℕ) (φ : Fin d → ℝ → ℝ) (a : Fin d → X),
    (∀ i, ContDiff ℝ ∞ (φ i) ∧ tsupport (φ i) ⊆ Ioo (-1:ℝ) 0 ∧ ∀ t, ‖φ i t‖ ≤ 1) ∧
    f = fun y => windowTest P φ a y • (1:D)}

theorem measurable_windowTest {o : X} (P : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    {d : ℕ} {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) (a : Fin d → X) :
    Measurable (windowTest (o := o) P φ a) :=
  (P.continuous.measurable.comp ((measurable_coord o).comp
      (measurable_fst.comp measurable_subtype_coe))).mul
    ((measurable_windowExterior hφ a).comp
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp measurable_subtype_coe)))

omit [TopologicalSpace X] [DiscreteTopology X] in
omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem norm_windowTest_le {o : X} (P : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    {d : ℕ} {φ : Fin d → ℝ → ℝ} (hφ : ∀ i t, ‖φ i t‖ ≤ 1) (a : Fin d → X) (y : RowIndex o) :
    ‖windowTest P φ a y‖ ≤ ‖P‖ * Fintype.card (Equiv.Perm (Fin d)) := by
  rw [windowTest, norm_mul]
  exact mul_le_mul (P.norm_coe_le_norm _) (norm_windowExterior_le hφ a _) (norm_nonneg _)
    (norm_nonneg _)

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem rowMul_one (a : D) : rowMul (1:D) a = a := by
  simp only [rowMul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_one]

theorem separating {o : X} {Z : RowIndex o → ℝ} (hZ : Measurable Z) {c : ℝ} (hc : 0 < c)
    (hcZ : ∀ y, c ≤ Z y) : Separating ((fun f y => (Z y)⁻¹ • f y) '' tests o D) where
  bounded := by
    rintro _ ⟨f, ⟨P, hP, d, φ, a, hφ, rfl⟩, rfl⟩
    have he : (fun y => (Z y)⁻¹ • (windowTest P φ a y • (1:D))) =
        fun y => ((Z y)⁻¹ * windowTest P φ a y) • (1:D) := funext fun y => smul_smul _ _ _
    simp only [he]
    have hpos : ∀ y, 0 < Z y := fun y => hc.trans_le (hcZ y)
    refine ⟨((hZ.inv.mul (measurable_windowTest P (fun i => (hφ i).1.continuous) a)).stronglyMeasurable).smul_const _,
      c⁻¹ * (‖P‖ * Fintype.card (Equiv.Perm (Fin d))) * ‖(1:D)‖, by positivity, fun y => ?_⟩
    rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg (hpos y).le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (inv_anti₀ hc (hcZ y))
      (norm_windowTest_le P (fun i t => (hφ i).2.2 t) a y) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  sep := by
    intro μ ν _ _ h
    have hpos : ∀ y, 0 < Z y := fun y => hc.trans_le (hcZ y)
    have hw : StronglyMeasurable fun y => (Z y)⁻¹ := hZ.inv.stronglyMeasurable
    have hwb : ∀ y, ‖(Z y)⁻¹‖ ≤ c⁻¹ := fun y => by
      rw [norm_inv, Real.norm_of_nonneg (hpos y).le]
      exact inv_anti₀ hc (hcZ y)
    have hwμ : μ.Integrable fun y => (Z y)⁻¹ :=
      Integrable.of_bound hw.aestronglyMeasurable c⁻¹ (ae_of_all _ hwb)
    have hwν : ν.Integrable fun y => (Z y)⁻¹ :=
      Integrable.of_bound hw.aestronglyMeasurable c⁻¹ (ae_of_all _ hwb)
    have : IsFiniteMeasure (μ.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)).variation :=
      isFiniteMeasure_variation_scalarDensity μ hwμ hwb
    have : IsFiniteMeasure (ν.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)).variation :=
      isFiniteMeasure_variation_scalarDensity ν hwν hwb
    have hemb : MeasurableEmbedding (Subtype.val : RowIndex o → ReducedWindow o × Finset ℕ) :=
      MeasurableEmbedding.subtype_coe (measurableSet_row o)
    have hscalar : ∀ P ∈ cylinderPolynomials (WindowCylinderIndex X), ∀ (d : ℕ)
        (φ : Fin d → ℝ → ℝ) (a : Fin d → X),
        (∀ i, ContDiff ℝ ∞ (φ i) ∧ tsupport (φ i) ⊆ Ioo (-1:ℝ) 0 ∧ ∀ t, ‖φ i t‖ ≤ 1) →
        ∫ᵛ y, windowTest P φ a y * (Z y)⁻¹ ∂[lsmul ℝ ℝ; μ] =
          ∫ᵛ y, windowTest P φ a y * (Z y)⁻¹ ∂[lsmul ℝ ℝ; ν] := by
      intro P hP d φ a hφ
      have hm : StronglyMeasurable fun y => windowTest P φ a y * (Z y)⁻¹ :=
        ((measurable_windowTest P (fun i => (hφ i).1.continuous) a).mul hZ.inv).stronglyMeasurable
      have hb : ∀ y, ‖windowTest P φ a y * (Z y)⁻¹‖ ≤ ‖P‖ * Fintype.card (Equiv.Perm (Fin d)) * c⁻¹ :=
        fun y => by
          rw [norm_mul]
          exact mul_le_mul (norm_windowTest_le P (fun i t => (hφ i).2.2 t) a y) (hwb y)
            (norm_nonneg _) (by positivity)
      have h1 := h _ ⟨_, ⟨P, hP, d, φ, a, hφ, rfl⟩, rfl⟩
      have he : ∀ z, (Z z)⁻¹ • (windowTest P φ a z • (1:D)) = (windowTest P φ a z * (Z z)⁻¹) • (1:D) :=
        fun z => by rw [smul_smul, mul_comm]
      simp only [he] at h1
      rw [integral_smul_column rowMul μ _ (Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)),
        integral_smul_column rowMul ν _ (Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)),
        rowMul_one, rowMul_one] at h1
      exact h1
    have hfaith : ∀ {a b : D}, (∀ v, rowMul v a = rowMul v b) → a = b := fun h => by
      simpa only [rowMul_one] using h 1
    have hmap : (μ.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)).map Subtype.val =
        (ν.withDensity (fun y => (Z y)⁻¹) (lsmul ℝ ℝ)).map Subtype.val := by
      have : StandardBorelSpace (ReducedWindow o) := (measurableSet_reducedWindow o).standardBorel
      apply markedRows_eq_of_vectorTests (fun x : ReducedWindow o => normalizedCylinderCoordinates x.val)
        (measurable_coord o) (injective_coord o) rowMul hfaith
      intro x j
      by_cases hj : j ⊆ Finset.range x.val.2.1
      · obtain ⟨φ, a, U, hφ, hU, hx, hloc⟩ := exists_windowExterior_near o x j hj
        have hm : StronglyMeasurable fun z : ReducedWindow o × Finset ℕ => windowExterior φ a (z.1.val, z.2) :=
          ((measurable_windowExterior (fun i => (hφ i).1.continuous) a).comp
            ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
        refine ⟨U, fun z => windowExterior φ a (z.1.val, z.2), Fintype.card (Equiv.Perm (Fin j.card)),
          hU, hx, hm, fun z => norm_windowExterior_le (fun i t => (hφ i).2.2 t) a _,
          fun y hy k => hloc y hy k, ?_⟩
        intro P hP v
        dsimp only
        have hPm : StronglyMeasurable fun z : ReducedWindow o × Finset ℕ =>
            P (normalizedCylinderCoordinates z.1.val) * windowExterior φ a (z.1.val, z.2) :=
          (P.continuous.stronglyMeasurable.comp_measurable
            ((measurable_coord o).comp measurable_fst)).mul hm
        have hPb : ∀ z : ReducedWindow o × Finset ℕ,
            ‖P (normalizedCylinderCoordinates z.1.val) * windowExterior φ a (z.1.val, z.2)‖ ≤
              ‖P‖ * Fintype.card (Equiv.Perm (Fin j.card)) := fun z => by
          rw [norm_mul]
          exact mul_le_mul (P.norm_coe_le_norm _) (norm_windowExterior_le (fun i t => (hφ i).2.2 t) a _)
            (norm_nonneg _) (norm_nonneg _)
        have hPm' : StronglyMeasurable fun y : RowIndex o =>
            P (normalizedCylinderCoordinates y.val.1.val) * windowExterior φ a (y.val.1.val, y.val.2) :=
          hPm.comp_measurable measurable_subtype_coe
        rw [integral_smul_column (D := D) (V := D) rowMul _ _
            (Integrable.of_bound hPm.aestronglyMeasurable _ (ae_of_all _ hPb)),
          integral_smul_column (D := D) (V := D) rowMul _ _
            (Integrable.of_bound hPm.aestronglyMeasurable _ (ae_of_all _ hPb)),
          hemb.integral_map_vectorMeasure, hemb.integral_map_vectorMeasure,
          integral_scalarDensity μ hw hwb hPm' (by positivity) (fun y => hPb y.val),
          integral_scalarDensity ν hw hwb hPm' (by positivity) (fun y => hPb y.val)]
        exact congrArg _ (hscalar P hP _ φ a hφ)
      · have hS : MeasurableSet {z : ReducedWindow o × Finset ℕ | z.2 = j ∧ z.1.val.2.1 = x.val.2.1} :=
          (measurable_snd (measurableSet_singleton j)).inter
            (((measurable_length o).comp measurable_fst) (measurableSet_singleton _))
        have hz : ∀ y : RowIndex o, (if y.val.2 = j ∧ y.val.1.val.2.1 = x.val.2.1 then (1:ℝ) else 0) = 0 :=
          fun y => ite_eq_right fun ⟨h1, h2⟩ => hj (by rw [← h1, ← h2]; exact y.property)
        refine ⟨{z | z.val.2.1 = x.val.2.1},
          fun z => if z.2 = j ∧ z.1.val.2.1 = x.val.2.1 then 1 else 0, 1,
          (isOpen_discrete {x.val.2.1}).preimage
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)),
          by simp, (Measurable.ite hS measurable_const measurable_const).stronglyMeasurable,
          fun z => by dsimp only; split_ifs <;> simp, fun y hy k => ?_, fun P _ v => ?_⟩
        · have hy' : y.val.2.1 = x.val.2.1 := hy
          simp [hy']
        · rw [hemb.integral_map_vectorMeasure, hemb.integral_map_vectorMeasure]
          simp only [hz, mul_zero, zero_smul, VectorMeasure.integral_zero]
    apply eq_of_withDensity_eq μ ν hZ hc hcZ
    ext E hE
    have := congrArg (fun ρ : VectorMeasure (ReducedWindow o × Finset ℕ) D => ρ (Subtype.val '' E)) hmap
    simpa only [VectorMeasure.map_apply _ hemb.measurable (hemb.measurableSet_image.2 hE),
      Set.preimage_image_eq _ Subtype.val_injective] using this

def wact {o : X} (Z : RowIndex o → ℝ) {M : ℝ≥0} (K : BoundedRows (RowIndex o) D M)
    (f : RowIndex o → D) : RowIndex o → D :=
  fun y => Z y • act K (fun z => (Z z)⁻¹ • f z) y

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSingletonClass X]
  [Countable X] [CompleteSpace D] in
theorem wact_smul {o : X} {Z : RowIndex o → ℝ} (hZ : ∀ y, Z y ≠ 0) {M : ℝ≥0}
    (K : BoundedRows (RowIndex o) D M) (g : RowIndex o → D) :
    wact Z K (fun z => Z z • g z) = fun y => Z y • act K g y := by
  have he : (fun z => (Z z)⁻¹ • (Z z • g z)) = g := funext fun z => inv_smul_smul₀ (hZ z) _
  funext y
  change Z y • act K (fun z => (Z z)⁻¹ • (Z z • g z)) y = Z y • act K g y
  rw [he]

theorem measure {o : X} {Z : RowIndex o → ℝ} (hZ : Measurable Z) {c : ℝ} (hc : 0 < c)
    (hcZ : ∀ y, c ≤ Z y) {M : ℝ≥0} (R S : BoundedRows (RowIndex o) D M)
    (hcomm : ∀ f ∈ tests o D, wact Z R (wact Z S f) = wact Z S (wact Z R f))
    (hsq : ∀ f ∈ tests o D,
      wact Z S (wact Z S f) + wact Z R (wact Z R (wact Z R f)) = wact Z R (wact Z R f))
    (y : RowIndex o) :
    (R.comp S).rows y = (S.comp R).rows y ∧
      (S.comp S).rows y = (R.comp R).rows y - ((R.comp R).comp R).rows y := by
  have hZ0 : ∀ y, Z y ≠ 0 := fun y => (hc.trans_le (hcZ y)).ne'
  have hcancel : ∀ {a b : RowIndex o → D}, (fun y => Z y • a y) = (fun y => Z y • b y) → a = b := by
    intro a b h
    funext y
    have := congrArg ((Z y)⁻¹ • ·) (congrFun h y)
    simpa only [inv_smul_smul₀ (hZ0 y)] using this
  have hT : ∀ f ∈ tests o D, ∃ g : RowIndex o → D,
      (fun y => (Z y)⁻¹ • f y) = g ∧ f = fun z => Z z • g z :=
    fun f _ => ⟨_, rfl, funext fun z => (smul_inv_smul₀ (hZ0 z) (f z)).symm⟩
  refine relations_of_tests R S (separating hZ hc hcZ) ?_ ?_ y
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hT f hf
    dsimp only
    rw [hg]
    have h := hcomm f hf
    rw [hfg] at h
    repeat rw [wact_smul hZ0] at h
    exact hcancel h
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hT f hf
    dsimp only
    rw [hg]
    have h := hsq f hf
    rw [hfg] at h
    repeat rw [wact_smul hZ0] at h
    apply hcancel
    rw [← h]
    funext y
    simp only [Pi.add_apply, smul_add]

end Rows

end Bost.Index

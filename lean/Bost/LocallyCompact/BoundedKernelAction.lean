module

public import Bost.LocallyCompact.VectorKernelActionFubini
public import Bost.LocallyCompact.VectorKernelFiniteRelations
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Bost.LocallyCompact.VectorKernelSampling

section Columns

variable (X V : Type*) [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

local instance (priority := 10) : TopologicalSpace X := ⊥
local instance (priority := 10) : DiscreteTopology X := discreteTopology_bot X

def measurableColumns : Submodule ℝ (X →ᵇ V) where
  carrier := {f | StronglyMeasurable (f : X → V)}
  zero_mem' := stronglyMeasurable_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

abbrev BoundedColumns := ↥(measurableColumns X V)

theorem isClosed_measurableColumns : IsClosed (measurableColumns X V : Set (X →ᵇ V)) := by
  apply SequentialSpace.isClosed_of_seq
  intro f g hf hfg
  exact stronglyMeasurable_of_tendsto atTop (fun n => hf n) (tendsto_pi_nhds.mpr fun x =>
    ((BoundedContinuousFunction.evalCLM ℝ (β := V) x).continuous.tendsto g).comp hfg)

instance [CompleteSpace V] : CompleteSpace (BoundedColumns X V) :=
  (isClosed_measurableColumns X V).completeSpace_coe

variable {X V}

def BoundedColumns.eval (x : X) : BoundedColumns X V →L[ℝ] V :=
  (BoundedContinuousFunction.evalCLM ℝ (β := V) x).comp (measurableColumns X V).subtypeL

@[simp] theorem BoundedColumns.eval_apply (x : X) (f : BoundedColumns X V) :
    BoundedColumns.eval x f = f.val x := rfl

theorem BoundedColumns.ext {f g : BoundedColumns X V} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

def BoundedColumns.ofFunction (f : X → V) (hf : StronglyMeasurable f)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) : BoundedColumns X V :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f M hM,hf⟩

@[simp] theorem BoundedColumns.ofFunction_apply (f : X → V) (hf : StronglyMeasurable f)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) (x : X) :
    (BoundedColumns.ofFunction f hf M hM).val x = f x := rfl

theorem BoundedColumns.norm_ofFunction_le (f : X → V) (hf : StronglyMeasurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖BoundedColumns.ofFunction f hf M hb‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr hb

theorem BoundedColumns.norm_apply_le (f : BoundedColumns X V) (x : X) : ‖f.val x‖ ≤ ‖f‖ :=
  f.val.norm_coe_le_norm x

theorem BoundedColumns.stronglyMeasurable (f : BoundedColumns X V) :
    StronglyMeasurable (fun x => f.val x) := f.property

theorem BoundedColumns.integrable (f : BoundedColumns X V) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => f.val x) μ :=
  (integrable_const ‖f‖).mono' f.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ f.norm_apply_le)

end Columns

variable {X D V : Type*} [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (B : V →L[ℝ] D →L[ℝ] V) (hB : ‖B‖ ≤ 1)
  (hBmul : ∀ (a b : D) (v : V), B v (a*b) = B (B v b) a)

namespace BoundedRows

variable {M N : ℝ≥0}

instance (K : BoundedRows X D M) (x : X) : IsFiniteMeasure (K.rows x).variation :=
  ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem realMass_le (K : BoundedRows X D M) (x : X) : (K.rows x).variation.real univ ≤ M := by
  simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (K.mass x)

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem norm_apply_le (K : BoundedRows X D M) (x : X) (E : Set X) : ‖K.rows x E‖ ≤ M :=
  (norm_measure_le_variation (μ := K.rows x)).trans
    ((measureReal_mono (subset_univ E)).trans (K.realMass_le x))

include hB in
omit [CompleteSpace V] [CompleteSpace D] in
theorem norm_action_le (K : BoundedRows X D M) (f : BoundedColumns X V) (x : X) :
    ‖∫ᵛ y, f.val y ∂[B; K.rows x]‖ ≤ (M:ℝ)*‖f‖ := by
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := K.rows x) (B := B)
    (ae_of_all _ f.norm_apply_le)).trans ?_
  calc
    ‖f‖ * ‖B‖ * (K.rows x).variation.real univ ≤ ‖f‖ * 1 * (M:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (K.realMass_le x)
        (by positivity) (by positivity)
    _ = (M:ℝ)*‖f‖ := by rw [mul_one,mul_comm]

include hB hBmul in
theorem measurable_action (K : BoundedRows X D M) (f : BoundedColumns X V) :
    StronglyMeasurable fun x => ∫ᵛ y, f.val y ∂[B; K.rows x] := by
  let μ : VectorMeasure X D := 0
  have : IsFiniteMeasure μ.variation := by
    change IsFiniteMeasure (0 : VectorMeasure X D).variation
    rw [variation_zero]
    infer_instance
  exact (integral_composeRow_action B hB hBmul μ K.rows K.mass K.measurable_eval
    (fun y => f.val y) f.stronglyMeasurable (norm_nonneg _) f.norm_apply_le).1

def action (K : BoundedRows X D M) : BoundedColumns X V →L[ℝ] BoundedColumns X V :=
  let L : BoundedColumns X V →ₗ[ℝ] BoundedColumns X V := {
    toFun := fun f => BoundedColumns.ofFunction _ (K.measurable_action B hB hBmul f) _
      (K.norm_action_le B hB f)
    map_add' := fun f g => BoundedColumns.ext fun x => VectorMeasure.integral_fun_add
      (f.integrable (K.rows x).variation) (g.integrable (K.rows x).variation)
    map_smul' := fun c f => BoundedColumns.ext fun x =>
      VectorMeasure.integral_fun_smul (K.rows x) B c (fun y => f.val y) }
  L.mkContinuous (M:ℝ) (fun f => BoundedColumns.norm_ofFunction_le _ _
    (by positivity) (K.norm_action_le B hB f))

@[simp] theorem action_apply (K : BoundedRows X D M) (f : BoundedColumns X V) (x : X) :
    (K.action B hB hBmul f).val x = ∫ᵛ y, f.val y ∂[B; K.rows x] := rfl

theorem norm_action (K : BoundedRows X D M) : ‖K.action B hB hBmul‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun f =>
    BoundedColumns.norm_ofFunction_le _ _ (by positivity) (K.norm_action_le B hB f)

theorem action_comp (K : BoundedRows X D M) (L : BoundedRows X D N) :
    (K.comp L).action B hB hBmul = (K.action B hB hBmul).comp (L.action B hB hBmul) := by
  apply ContinuousLinearMap.ext
  intro f
  apply BoundedColumns.ext
  intro x
  exact (integral_composeRow_action B hB hBmul (K.rows x) L.rows L.mass L.measurable_eval
    _ f.stronglyMeasurable (norm_nonneg _) f.norm_apply_le).2

def sub (K : BoundedRows X D M) (L : BoundedRows X D N) : BoundedRows X D (M+N) where
  rows x := K.rows x-L.rows x
  mass x := by
    rw [ENNReal.coe_add]
    exact (Measure.le_iff'.mp (variation_sub_le (μ := K.rows x) (ν := L.rows x)) univ).trans (by
      rw [Measure.add_apply]
      exact add_le_add (K.mass x) (L.mass x))
  measurable_eval E hE := by
    simp only [_root_.sub_apply]
    exact (K.measurable_eval E hE).sub (L.measurable_eval E hE)

theorem action_sub (K : BoundedRows X D M) (L : BoundedRows X D N) :
    (K.sub L).action B hB hBmul = K.action B hB hBmul-L.action B hB hBmul := by
  apply ContinuousLinearMap.ext
  intro f
  apply BoundedColumns.ext
  intro x
  exact VectorMeasure.integral_sub_vectorMeasure (f.integrable (K.rows x).variation)
    (f.integrable (L.rows x).variation)

variable {C : ℕ → ℝ≥0}

def series (K : ∀ i, BoundedRows X D (C i)) (hC : Summable fun i => (C i : ℝ)) :
    BoundedRows X D ⟨∑' i, (C i : ℝ),tsum_nonneg fun i => (C i).coe_nonneg⟩ where
  rows x := rowSeries (fun i => (K i).rows x) (fun i => (C i : ℝ)) (fun i => (C i).coe_nonneg)
    (fun i => by simpa using (K i).mass x) hC
  mass x := (variation_rowSeries_le (fun i => (K i).rows x) (fun i => (C i : ℝ))
    (fun i => (C i).coe_nonneg) (fun i => by simpa using (K i).mass x) hC).trans_eq
      (ENNReal.ofReal_coe_nnreal (p := ⟨∑' i, (C i : ℝ), tsum_nonneg fun i => (C i).coe_nonneg⟩))
  measurable_eval E hE := by
    simp only [rowSeries_apply]
    apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℕ))
      (f := fun n : Finset ℕ => fun x => ∑ i ∈ n, (K i).rows x E)
    · intro n
      exact Finset.stronglyMeasurable_fun_sum n (fun i _ => (K i).measurable_eval E hE)
    · exact tendsto_pi_nhds.mpr fun x => (hC.of_norm_bounded fun i => (K i).norm_apply_le x E).hasSum

theorem action_series (K : ∀ i, BoundedRows X D (C i)) (hC : Summable fun i => (C i : ℝ)) :
    HasSum (fun i => (K i).action B hB hBmul) ((series K hC).action B hB hBmul) := by
  have hs : Summable fun i => (K i).action B hB hBmul :=
    hC.of_norm_bounded (f := fun i => (K i).action B hB hBmul) fun i => norm_action B hB hBmul (K i)
  have hEq : (∑' i, (K i).action B hB hBmul) = (series K hC).action B hB hBmul := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedColumns.ext
    intro x
    let L := (BoundedColumns.eval x).comp (ContinuousLinearMap.apply ℝ (BoundedColumns X V) f)
    change L (∑' i, (K i).action B hB hBmul) = _
    exact ((L.hasSum hs.hasSum).unique (integral_rowSeries_action B hB
      (fun i => (K i).rows x) (fun i => (C i : ℝ)) (fun i => (C i).coe_nonneg)
      (fun i => by simpa using (K i).mass x) hC (fun y => f.val y) f.stronglyMeasurable
      (norm_nonneg _) f.norm_apply_le))
  exact hEq ▸ hs.hasSum

theorem rows_eq_of_action_eq (hfaith : ∀ {a b : D}, (∀ v, B v a = B v b) → a = b)
    (K : BoundedRows X D M) (L : BoundedRows X D N)
    (h : K.action B hB hBmul = L.action B hB hBmul) (x : X) : K.rows x = L.rows x := by
  ext E hE
  apply hfaith
  intro v
  let f : BoundedColumns X V := BoundedColumns.ofFunction (E.indicator fun _ => v)
    (stronglyMeasurable_const.indicator hE) ‖v‖ (fun y => by
      by_cases hy : y ∈ E <;> simp [hy])
  have he := congrArg (fun T : BoundedColumns X V →L[ℝ] BoundedColumns X V => (T f).val x) h
  simp only [action_apply] at he
  change (∫ᵛ y, E.indicator (fun _ => v) y ∂[B; K.rows x]) =
    ∫ᵛ y, E.indicator (fun _ => v) y ∂[B; L.rows x] at he
  simpa only [VectorMeasure.integral_indicator_const v hE] using he

end BoundedRows
end Bost.LocallyCompact.VectorKernelSampling

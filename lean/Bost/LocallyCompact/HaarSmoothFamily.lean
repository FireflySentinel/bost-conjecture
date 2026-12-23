module

public import Bost.An.Rows.Uniform
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory BoundedContinuousFunction
open scoped ContDiff

namespace Bost.LocallyCompact

section ClosedSubmodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Submodule ℝ V) (hS : IsClosed (S : Set V))
  {f : E → V} (hfS : ∀ x, f x ∈ S)

omit [FiniteDimensional ℝ E] in
include hS hfS in
private theorem fderiv_mem_closedSubmodule (hd : Differentiable ℝ f) (x y : E) : fderiv ℝ f x y ∈ S := by
  have hline : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have hF : HasDerivAt (fun t : ℝ => f (x+t • y)) (fderiv ℝ f x y) 0 := by
    have hh := (hd x).hasFDerivAt
    have hx : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • y) := by simpa only [zero_smul,add_zero] using hh
    exact hx.comp_hasDerivAt 0 hline
  refine hS.mem_of_tendsto hF.tendsto_slope (Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem (hfS _) (hfS _))

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_closedSubmodule (hd : Differentiable ℝ f) (x : E) :
    HasFDerivAt (fun y => (⟨f y,hfS y⟩ : S))
      ((fderiv ℝ f x).codRestrict S (fderiv_mem_closedSubmodule S hS hfS hd x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  exact Asymptotics.isLittleO_iff.mp (hd x).hasFDerivAt.isLittleO hc

include hS in
theorem contDiff_closedSubmodule {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => (⟨f x,hfS x⟩ : S)) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hf.continuous.subtype_mk hfS
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply] at hf ⊢
    refine ⟨fun x => (hasFDerivAt_closedSubmodule S hS hfS hf.1 x).differentiableAt,
      fun h => (by simp at h),fun y => ?_⟩
    have h := ih (fderiv_mem_closedSubmodule S hS hfS hf.1 · y) (hf.2.2 y)
    have he (x : E) : fderiv ℝ (fun y => (⟨f y,hfS y⟩ : S)) x y =
        (⟨fderiv ℝ f x y,fderiv_mem_closedSubmodule S hS hfS hf.1 x y⟩ : S) := by
      rw [(hasFDerivAt_closedSubmodule S hS hfS hf.1 x).fderiv]
      rfl
    simpa only [he] using h

end ClosedSubmodule

open Bost.An.Rows

variable {ι κ : Type*} {A : Type*} [MeasurableSpace κ]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def stronglyMeasurableSlices : Submodule ℝ (BFamily (ι × κ) A) where
  carrier := {f | ∀ i, StronglyMeasurable fun t => atLabel (i,t) f}
  zero_mem' _ := by simp only [map_zero]; exact stronglyMeasurable_const
  add_mem' hf hg i := by simp only [map_add]; exact (hf i).add (hg i)
  smul_mem' c f hf i := by simp only [map_smul]; exact (hf i).const_smul c

omit [CompleteSpace A] in
private theorem isClosed_stronglyMeasurableSlices :
    IsClosed (↑(stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A)) : Set (BFamily (ι × κ) A)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f F hf hF i
  exact stronglyMeasurable_of_tendsto atTop (fun n => hf n i)
    (tendsto_pi_nhds.mpr fun t => (atLabel (i,t)).continuous.tendsto _ |>.comp hF)

structure HaarFamilyWeight (μ : Measure κ) (C : ℝ) where
  act : ι → κ → A →L[ℝ] A
  measured : ∀ i a, StronglyMeasurable fun t => act i t a
  bound : ι → κ → ℝ
  integrable : ∀ i, Integrable (bound i) μ
  nonneg : 0 ≤ C
  mass_le : ∀ i, (∫ t, bound i t ∂μ) ≤ C
  op_norm_le : ∀ i t, ‖act i t‖ ≤ bound i t

namespace HaarFamilyWeight

variable {μ : Measure κ} {C : ℝ} (w : HaarFamilyWeight (ι := ι) (A := A) μ C)

def reindex {ι' : Type*} (c : ι' → ι) : HaarFamilyWeight (ι := ι') (A := A) μ C where
  act i := w.act (c i)
  measured i := w.measured (c i)
  bound i := w.bound (c i)
  integrable i := w.integrable (c i)
  nonneg := w.nonneg
  mass_le i := w.mass_le (c i)
  op_norm_le i := w.op_norm_le (c i)

omit [CompleteSpace A] in
theorem stronglyMeasurable_apply {g : κ → A} (hg : StronglyMeasurable g) (i : ι) :
    StronglyMeasurable (fun t => w.act i t (g t)) := by
  classical
  let F := hg.approx
  have hs (n : ℕ) : StronglyMeasurable (fun t => w.act i t (F n t)) := by
    have he (t : κ) : w.act i t (F n t) =
        ∑ a ∈ (F n).range, ((F n) ⁻¹' {a}).indicator (fun s => w.act i s a) t := by
      rw [Finset.sum_eq_single (F n t)]
      · simp
      · intro a _ ha
        exact indicator_of_notMem (fun hh => ha (Eq.symm hh)) _
      · exact fun h => (h (SimpleFunc.mem_range_self _ _)).elim
    simp_rw [he]
    let C := fun a => ((F n) ⁻¹' {a}).indicator (fun s => w.act i s a)
    have he : (fun t => ∑ a ∈ (F n).range, C a t) = ∑ a ∈ (F n).range, C a := by
      funext t
      rw [Finset.sum_apply]
    change StronglyMeasurable (fun t => ∑ a ∈ (F n).range, C a t)
    rw [he]
    exact Finset.stronglyMeasurable_sum (F n).range (fun a _ => (w.measured i a).indicator ((F n).measurableSet_fiber a))
  exact stronglyMeasurable_of_tendsto atTop hs
    (tendsto_pi_nhds.mpr fun t => (w.act i t).continuous.tendsto _ |>.comp (hg.tendsto_approx t))

omit [CompleteSpace A] in
theorem integrable_apply (f : stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A)) (i : ι) :
    Integrable (fun t => w.act i t (atLabel (i,t) f.val)) μ := by
  refine ((w.integrable i).mul_const ‖f.val‖).mono'
    (w.stronglyMeasurable_apply (f.property i) i).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => ((w.act i t).le_opNorm _).trans
    (mul_le_mul (w.op_norm_le i t) (norm_coe_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans (w.op_norm_le i t)))

omit [CompleteSpace A] in
theorem norm_integral_apply_le (f : stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A)) (i : ι) :
    ‖∫ t, w.act i t (atLabel (i,t) f.val) ∂μ‖ ≤ C*‖f.val‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (w.integrable_apply f i).norm ((w.integrable i).mul_const ‖f.val‖) ?_).trans ?_
  · intro t
    exact ((w.act i t).le_opNorm _).trans (mul_le_mul (w.op_norm_le i t) (norm_coe_le_norm _ _)
      (norm_nonneg _) ((norm_nonneg _).trans (w.op_norm_le i t)))
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (w.mass_le i) (norm_nonneg _)

def op : stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A) →L[ℝ] BFamily ι A :=
  LinearMap.mkContinuous {
    toFun := fun f => bf (fun i => ∫ t, w.act i t (atLabel (i,t) f.val) ∂μ) _ (w.norm_integral_apply_le f)
    map_add' f g := by
      ext i
      let j := i.ofTopology
      change (∫ t, w.act j t (atLabel (j,t) (f.val+g.val)) ∂μ) =
        (∫ t, w.act j t (atLabel (j,t) f.val) ∂μ)+(∫ t, w.act j t (atLabel (j,t) g.val) ∂μ)
      simp only [map_add,integral_add (w.integrable_apply f j) (w.integrable_apply g j)]
    map_smul' c f := by
      ext i
      let j := i.ofTopology
      change (∫ t, w.act j t (atLabel (j,t) (c • f.val)) ∂μ) = c • (∫ t, w.act j t (atLabel (j,t) f.val) ∂μ)
      simp only [map_smul,integral_smul]
  } C (fun f => (BoundedContinuousFunction.norm_le (mul_nonneg w.nonneg (norm_nonneg f))).mpr
    fun i => w.norm_integral_apply_le f i.ofTopology)

omit [CompleteSpace A] in
theorem smooth {f : ι × κ → (ℤ → ℝ) → A} (hf : SmoothFamily f)
    (hm : ∀ v i, StronglyMeasurable fun t => f (i,t) v) :
    SmoothFamily (fun i v => ∫ t, w.act i t (f (i,t) v) ∂μ) := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,he⟩ := hf.run v hv
  have hma (x : E) : a x ∈ stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A) := by
    intro i
    simpa only [he] using hm (v x) i
  let g (x : E) : stronglyMeasurableSlices (ι := ι) (κ := κ) (A := A) := ⟨a x,hma x⟩
  have hg : ContDiff ℝ ∞ g := contDiff_infty.mpr fun n =>
    contDiff_closedSubmodule _ isClosed_stronglyMeasurableSlices hma (contDiff_infty.mp ha n)
  refine ⟨fun x => w.op (g x),w.op.contDiff.comp hg,fun x i => ?_⟩
  change (∫ t, w.act i t (atLabel (i,t) (a x)) ∂μ) = _
  simp only [he]

end HaarFamilyWeight

omit [CompleteSpace A] in
theorem smoothFamily_mapContinuousLinear {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : ι → (ℤ → ℝ) → A} (L : A →L[ℝ] D) (hf : SmoothFamily f) :
    SmoothFamily fun i v => L (f i v) := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨F,hF,h⟩ := hf.run v hv
  let T := L.compLeftContinuousBounded (WithDiscreteTopology ι)
  refine ⟨fun e => T (F e),T.contDiff.comp hF,fun e i => ?_⟩
  change L (atLabel i (F e)) = _
  rw [h]

end Bost.LocallyCompact

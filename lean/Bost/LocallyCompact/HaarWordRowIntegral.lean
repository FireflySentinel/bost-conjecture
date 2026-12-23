module

public import Bost.LocallyCompact.CosetKernelRows
public import Bost.LocallyCompact.VectorKernelSeriesIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal Topology NNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {T Y D : Type*} [MeasurableSpace T] [MeasurableSpace Y]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

theorem integral_mapped_smulDensity (τ : Measure T) (χ : T → ℝ) (hχ : Integrable χ τ)
    (read : T → Y) (hread : Measurable read) (P : D) (f : Y → D)
    (hf : StronglyMeasurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C) :
    (∫ᵛ y, f y ∂[rowMul; (τ.withDensityᵥ (fun t => χ t • P)).map read]) =
      P*(∫ t, χ t • f (read t) ∂τ) := by
  classical
  let μ₀ := τ.withDensityᵥ (fun t => χ t • P)
  let μ := μ₀.map read
  have hi := hχ.smul_const P
  let : IsFiniteMeasure μ₀.variation := by
    constructor
    change (τ.withDensityᵥ (fun t => χ t • P)).variation univ < ∞
    rw [Measure.variation_withDensityᵥ hi,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral
  let : IsFiniteMeasure μ.variation := inferInstanceAs (IsFiniteMeasure (μ₀.map read).variation)
  let F := hf.approxBounded C
  have hleft : Tendsto (fun n => ∫ᵛ y, F n y ∂[rowMul; μ]) atTop
      (𝓝 (∫ᵛ y, f y ∂[rowMul; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hC n))
      (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hb y))
  have hright : Tendsto (fun n => ∫ t, χ t • F n (read t) ∂τ) atTop
      (𝓝 (∫ t, χ t • f (read t) ∂τ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => ‖χ t‖*C)
      (fun n => hχ.aestronglyMeasurable.smul ((F n).stronglyMeasurable.comp_measurable hread).aestronglyMeasurable)
      (hχ.norm.mul_const C)
      (fun n => ae_of_all _ fun t => (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hf.norm_approxBounded_le hC n (read t)) (norm_nonneg _)))
      (ae_of_all _ fun t => tendsto_const_nhds.smul (hf.tendsto_approxBounded_of_norm_le (hb (read t))))
  have he (n : ℕ) : (∫ᵛ y, F n y ∂[rowMul; μ]) = P*(∫ t, χ t • F n (read t) ∂τ) := by
    have hsimple : (∫ᵛ y, F n y ∂[rowMul; μ]) = ∑ a ∈ (F n).range, μ ((F n) ⁻¹' {a})*a := by
      rw [VectorMeasure.integral_eq_setToFun]
      rw [setToFun_simpleFunc _ (F n) (F n).integrable_of_isFiniteMeasure]
      rfl
    let E := fun a : D => read ⁻¹' ((F n) ⁻¹' {a})
    have hE (a : D) : MeasurableSet (E a) := hread ((F n).measurableSet_fiber a)
    have hterm (t : T) : χ t • F n (read t) =
        ∑ a ∈ (F n).range, (E a).indicator (fun v => χ v • a) t := by
      rw [Finset.sum_eq_single (F n (read t))]
      · simp [E]
      · intro a _ ha
        have hh : t ∉ E a := fun hx => ha (Eq.symm hx)
        exact indicator_of_notMem hh _
      · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
    have hmeas (a : D) : μ ((F n) ⁻¹' {a}) = (∫ t in E a, χ t ∂τ) • P := by
      change (τ.withDensityᵥ (fun t => χ t • P)).map read ((F n) ⁻¹' {a}) = _
      rw [VectorMeasure.map_apply _ hread ((F n).measurableSet_fiber a),
        withDensityᵥ_apply hi (hE a),integral_smul_const]
    rw [hsimple]
    simp_rw [hmeas,hterm]
    rw [integral_finsetSum _ (fun a _ => (hχ.smul_const a).indicator (hE a)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MeasureTheory.integral_indicator (hE a),integral_smul_const,smul_mul_assoc,mul_smul_comm]
  exact tendsto_nhds_unique hleft (by simpa only [he] using hright.const_mul P)

end Bost.LocallyCompact.VectorKernelSampling

namespace Bost.LocallyCompact

open VectorKernelSampling

variable {𝕜 G A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

local instance : NormedAlgebra ℝ (BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :=
  NormedAlgebra.restrictScalars ℝ 𝕜 _

omit [T2Space G] in
theorem integral_cosetRowSeries (degree : ℕ → ℕ)
    (τ : ∀ k, Measure (Fin (degree k) → NNReal))
    (χ : ∀ k, (Fin (degree k) → NNReal) → ℝ) (hχ : ∀ k, Integrable (χ k) (τ k))
    (read : ∀ k, (Fin (degree k) → NNReal) → Y) (hread : ∀ k, Measurable (read k))
    (P : ℕ → BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (hs : Summable fun k => (∫ t, |χ k t| ∂τ k)*‖P k‖)
    (Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)))
    (hQ : ∀ E : Set Y, MeasurableSet E → Q E = ∑' k, (∫ t in read k ⁻¹' E, χ k t ∂τ k) • P k)
    (f : Y → BanachUnitization 𝕜 (HaarCrossedProduct α μ)) (hf : StronglyMeasurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) :
    (∫ᵛ y, f y ∂[rowMul; Q]) = ∑' k, P k * (∫ t, χ k t • f (read k t) ∂τ k) := by
  let K := fun k => wordBlockRow α μ (τ k) (χ k) (read k) (P k)
  let C := fun k => (∫ t, |χ k t| ∂τ k)*‖P k‖
  have hC (k : ℕ) : 0 ≤ C k := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg _)
  have hK (k : ℕ) : (K k).variation univ ≤ ENNReal.ofReal (C k) :=
    variation_wordBlockRow_le α μ (τ k) (χ k) (hχ k) (hread k) (P k)
  have hEq : Q = rowSeries K C hC hK hs := by
    ext E hE
    rw [hQ E hE,rowSeries_apply]
    exact tsum_congr fun k => (wordBlockRow_apply α μ (τ k) (χ k) (hχ k) (hread k) (P k) hE).symm
  rw [hEq,integral_rowSeries K C hC hK hs f hf hM hb]
  exact tsum_congr fun k => integral_mapped_smulDensity (τ k) (χ k) (hχ k) (read k) (hread k)
    (P k) f hf hM hb

end Bost.LocallyCompact

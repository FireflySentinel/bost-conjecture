module

public import Bost.LocallyCompact.CosetKernelRows
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure Bost.Analytic
open scoped NNReal ENNReal Topology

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
theorem variation_wordBlockRow_sub_le {m : ℕ} (τ : Measure (Fin m → NNReal))
    (χ ψ : (Fin m → NNReal) → ℝ) (hχ : Integrable χ τ) (hψ : Integrable ψ τ)
    {read : (Fin m → NNReal) → Y} (hread : Measurable read)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    (wordBlockRow α μ τ χ read P-wordBlockRow α μ τ ψ read P).variation univ ≤
      ENNReal.ofReal ((∫ t, |χ t-ψ t| ∂τ)*‖P‖) := by
  have he : wordBlockRow α μ τ χ read P-wordBlockRow α μ τ ψ read P =
      wordBlockRow α μ τ (fun t => χ t-ψ t) read P := by
    ext E hE
    have hsub : Integrable (fun t => χ t-ψ t) τ := hχ.sub hψ
    rw [_root_.sub_apply,wordBlockRow_apply α μ τ χ hχ hread P hE,
      wordBlockRow_apply α μ τ ψ hψ hread P hE,
      wordBlockRow_apply α μ τ _ hsub hread P hE,
      integral_sub hχ.integrableOn hψ.integrableOn,sub_smul]
  rw [he]
  exact variation_wordBlockRow_le α μ τ _ (hχ.sub hψ) hread P

theorem tendsto_wordBlockRow_sub_zero {m : ℕ} {S : Type*} {l : Filter S} [l.IsCountablyGenerated]
    (τ : Measure (Fin m → NNReal)) (χ : S → (Fin m → NNReal) → ℝ) (ψ : (Fin m → NNReal) → ℝ)
    (hχ : ∀ x, Integrable (χ x) τ) (hψ : Integrable ψ τ)
    {read : (Fin m → NNReal) → Y} (hread : Measurable read)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) (M : (Fin m → NNReal) → ℝ)
    (hM : Integrable M τ) (hb : ∀ᶠ x in l, ∀ᵐ t ∂τ, |χ x t-ψ t| ≤ M t)
    (hc : ∀ᵐ t ∂τ, Tendsto (fun x => χ x t) l (𝓝 (ψ t))) :
    Tendsto (fun x => (wordBlockRow α μ τ (χ x) read P-wordBlockRow α μ τ ψ read P).variation univ)
      l (𝓝 0) := by
  have hd : Tendsto (fun x => ∫ t, |χ x t-ψ t| ∂τ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun x t => |χ x t-ψ t|) (f := fun _ => (0:ℝ)) M
      (Eventually.of_forall fun x => ((hχ x).sub hψ).abs.aestronglyMeasurable)
      (hb.mono fun _ hx => hx.mono fun _ ht => by simpa only [Real.norm_eq_abs,abs_abs] using ht) hM
      (hc.mono fun t ht => by simpa only [sub_self,abs_zero] using (ht.sub_const (ψ t)).abs)
    simpa only [integral_zero] using h
  have hd' := ENNReal.tendsto_ofReal (hd.mul_const ‖P‖)
  rw [zero_mul,ENNReal.ofReal_zero] at hd'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
    (fun _ => bot_le) (fun x => variation_wordBlockRow_sub_le α μ τ (χ x) ψ (hχ x) hψ hread P)

theorem tendsto_wordBlockRow_sub_zero_of_compact {m : ℕ} {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] {U : Set S} (hU : IsCompact U) {W : Set (Fin m → NNReal)} (hW : IsCompact W)
    (τ : Measure (Fin m → NNReal)) [IsFiniteMeasure τ] (hτ : ∀ᵐ t ∂τ, t ∈ W)
    (χ : S → (Fin m → NNReal) → ℝ) (hχ : Continuous (fun z : S × (Fin m → NNReal) => χ z.1 z.2))
    {read : (Fin m → NNReal) → Y} (hread : Measurable read)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) {s : S} (hs : s ∈ U) :
    Tendsto (fun x => (wordBlockRow α μ τ (χ x) read P-wordBlockRow α μ τ (χ s) read P).variation univ)
      (𝓝[U] s) (𝓝 0) := by
  classical
  let g := fun x t => if x ∈ U then χ x t else 0
  obtain ⟨C,hC⟩ := (hU.prod hW).exists_bound_of_continuousOn hχ.continuousOn
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have hUev : ∀ᶠ x in 𝓝[U] s, x ∈ U := self_mem_nhdsWithin
  have hg (x : S) : Integrable (g x) τ := by
    by_cases hx : x ∈ U
    · simp only [g,hx,ite_true]
      have hc : Continuous (χ x) := hχ.comp (continuous_const.prodMk continuous_id)
      refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
      exact hτ.mono fun t ht => (hC (x,t) ⟨hx,ht⟩).trans (le_max_right _ _)
    · simp only [g,hx,ite_false,integrable_const]
  have hbound : ∀ᶠ x in 𝓝[U] s, ∀ᵐ t ∂τ, |g x t-g s t| ≤ 2*M := by
    filter_upwards [hUev] with x hx
    exact hτ.mono fun t ht => by
      simp only [g,hx,hs,ite_true]
      have hx₀ := (hC (x,t) ⟨hx,ht⟩).trans (le_max_right 0 C)
      have hs₀ := (hC (s,t) ⟨hs,ht⟩).trans (le_max_right 0 C)
      rw [Real.norm_eq_abs] at hx₀ hs₀
      exact ((abs_sub _ _).trans (add_le_add hx₀ hs₀)).trans_eq (by ring)
  have hcont : ∀ᵐ t ∂τ, Tendsto (fun x => g x t) (𝓝[U] s) (𝓝 (g s t)) := by
    refine ae_of_all _ fun t => ?_
    have hc : Continuous (fun x => χ x t) := hχ.comp (continuous_id.prodMk continuous_const)
    have he : (fun x => g x t) =ᶠ[𝓝[U] s] fun x => χ x t :=
      hUev.mono fun x hx => by simp only [g,hx,ite_true]
    have h : Tendsto (fun x => χ x t) (𝓝[U] s) (𝓝 (χ s t)) := hc.continuousAt.continuousWithinAt
    simpa only [g,hs,ite_true] using h.congr' he.symm
  have h := tendsto_wordBlockRow_sub_zero α μ τ g (g s) hg (hg s) hread P (fun _ => 2*M)
    (integrable_const _) hbound hcont
  refine h.congr' ?_
  exact hUev.mono fun x hx => by simp only [g,hx,hs,ite_true]

end Bost.LocallyCompact

namespace Bost.LocallyCompact.VectorKernelSampling

variable {Y D S : Type*} [MeasurableSpace Y] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] in
theorem tendsto_rowSeries_sub_zero {l : Filter S} (K : S → ℕ → VectorMeasure Y D)
    (L : ℕ → VectorMeasure Y D) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (hs : Summable C)
    (hK : ∀ x i, (K x i).variation univ ≤ ENNReal.ofReal (C i))
    (hL : ∀ i, (L i).variation univ ≤ ENNReal.ofReal (C i))
    (h : ∀ i, Tendsto (fun x => (K x i-L i).variation univ) l (𝓝 0)) :
    Tendsto (fun x => (rowSeries (K x) C hC (hK x) hs-rowSeries L C hC hL hs).variation univ) l (𝓝 0) := by
  let e := fun x i => (K x i-L i).variation.real univ
  have hbound (x : S) (i : ℕ) : (K x i-L i).variation univ ≤ ENNReal.ofReal (2*C i) := by
    have h' := (variation_sub_le (μ := K x i) (ν := L i)) univ
    change _ ≤ (K x i).variation univ+(L i).variation univ at h'
    rw [two_mul,ENNReal.ofReal_add (hC i) (hC i)]
    exact h'.trans (add_le_add (hK x i) (hL i))
  have he₀ (x : S) (i : ℕ) : 0 ≤ e x i := ENNReal.toReal_nonneg
  have he (x : S) (i : ℕ) : ‖e x i‖ ≤ 2*C i := by
    rw [Real.norm_of_nonneg (he₀ x i)]
    have hn : 0 ≤ 2*C i := mul_nonneg (by norm_num) (hC i)
    simpa only [e,Measure.real,ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x i)
  have hmass (x : S) (i : ℕ) : (K x i-L i).variation univ ≤ ENNReal.ofReal (e x i) := by
    change _ ≤ ENNReal.ofReal ((K x i-L i).variation univ).toReal
    rw [ENNReal.ofReal_toReal ((hbound x i).trans_lt ENNReal.ofReal_lt_top).ne]
  have he' (i : ℕ) : Tendsto (fun x => e x i) l (𝓝 0) := by
    simpa only [e,Measure.real,ENNReal.toReal_zero,Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (h i)
  have hsum : Tendsto (fun x => ∑' i, e x i) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := e) (g := fun _ => (0:ℝ)) (hs.mul_left 2) he' (Eventually.of_forall he)
  have hs' (x : S) : Summable (e x) := (hs.mul_left 2).of_norm_bounded (he x)
  have ht := ENNReal.tendsto_ofReal hsum
  rw [ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun x => variation_rowSeries_sub_le (K x) L C (e x) hC (he₀ x) (hK x) hL (hmass x) hs (hs' x))

end Bost.LocallyCompact.VectorKernelSampling
